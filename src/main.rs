mod ast;
mod check;
mod codegen;
mod inline;
mod lexer;
mod parser;
mod review;
mod solver;
mod spec;
mod verify;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

pub struct Error {
    pub line: usize,
    pub msg: String,
}

impl Error {
    pub fn new(line: usize, msg: impl Into<String>) -> Self {
        Error { line, msg: msg.into() }
    }
}

const USAGE: &str = "Sloop 0.4

  sloop check <file.sloop>              check types, effects and contracts
  sloop review <file.sloop>             show only what a human needs to read
  sloop run   <file.sloop>              compile and run
  sloop build <file.sloop> [-o <out>]   compile natively (out.o = object file only)

Options:
  --release     full optimization (-O3 -march=native)
  --strict      error if something cannot be proven
  --no-verify   do not prove, check everything at runtime
  --emit-llvm   print LLVM IR
  --json        messages as JSON (for AI tools)
  --no-cache    do not reuse earlier proofs";

#[derive(Default)]
struct Opts {
    release: bool,
    strict: bool,
    no_verify: bool,
    emit_llvm: bool,
    json: bool,
    no_cache: bool,
    out: Option<PathBuf>,
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 32 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn say(o: &Opts, level: &str, file: &str, line: usize, msg: &str) {
    if o.json {
        eprintln!(
            "{{\"level\":{},\"file\":{},\"line\":{line},\"message\":{}}}",
            json_str(level),
            json_str(file),
            json_str(msg)
        );
    } else {
        eprintln!("{file}:{line}: {level}: {msg}");
    }
}

fn compile(path: &str, o: &Opts, review: bool) -> Result<String, ()> {
    let fail = |e: Error| say(o, "error", path, e.line, &e.msg);
    let src = std::fs::read_to_string(path).map_err(|e| fail(Error::new(0, e.to_string())))?;
    let toks = lexer::lex(&src).map_err(|(l, m)| fail(Error::new(l, m)))?;
    let mut program = parser::Parser::new(toks).program().map_err(fail)?;
    inline::expand(&mut program).map_err(fail)?;
    let types = check::check(&program).map_err(fail)?;
    let specs = spec::tables(&program.specs).map_err(fail)?;
    let report = if o.no_verify {
        verify::Report::default()
    } else {
        verify::verify(&program, &types, &specs, !o.no_cache).map_err(fail)?
    };
    if review {
        if o.no_verify {
            eprintln!("sloop: review needs proofs, drop --no-verify");
            return Err(());
        }
        print!("{}", review::render(&src, &program, &report.unproven));
        if o.strict && !report.unproven.is_empty() {
            return Err(());
        }
        return Ok(String::new());
    }
    if !o.no_verify {
        let level = if o.strict { "error" } else { "warning" };
        for (line, what) in &report.unproven {
            let tail = if o.strict { "" } else { " (checked at runtime)" };
            say(o, level, path, *line, &format!("not proven: {what}{tail}"));
        }
        eprintln!("sloop: {} proven, {} not proven", report.proven.len(), report.unproven.len());
        if o.strict && !report.unproven.is_empty() {
            return Err(());
        }
    }
    Ok(codegen::emit(&program, &types, &specs, &(&report.proven | &report.hints)))
}

fn clang(ir: &str, out: &Path, o: &Opts) -> Result<(), ()> {
    let mut ll = out.as_os_str().to_owned();
    ll.push(".ll");
    let ll = PathBuf::from(ll);
    std::fs::write(&ll, ir).map_err(|e| eprintln!("sloop: {e}"))?;
    let cc = std::env::var("SLOOP_CLANG").unwrap_or_else(|_| "clang".into());
    let mut cmd = Command::new(cc);
    cmd.arg("-Wno-override-module").arg(&ll).arg("-o").arg(out);
    if o.release {
        cmd.args(["-O3", "-march=native"]);
    } else {
        cmd.arg("-O1");
    }
    if out.extension().is_some_and(|e| e == "o") {
        cmd.arg("-c");
    }
    let status = cmd.status();
    let _ = std::fs::remove_file(&ll);
    match status {
        Ok(s) if s.success() => Ok(()),
        Ok(_) => Err(eprintln!("sloop: clang failed")),
        Err(e) => Err(eprintln!("sloop: could not start clang: {e}")),
    }
}

fn run() -> Result<u8, ()> {
    let mut o = Opts::default();
    let mut pos = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--release" => o.release = true,
            "--strict" => o.strict = true,
            "--no-verify" => o.no_verify = true,
            "--emit-llvm" => o.emit_llvm = true,
            "--json" => o.json = true,
            "--no-cache" => o.no_cache = true,
            "-o" => o.out = args.next().map(PathBuf::from),
            _ => pos.push(a),
        }
    }
    let [cmd, file] = pos.as_slice() else {
        eprintln!("{USAGE}");
        return Err(());
    };
    if !["check", "review", "run", "build"].contains(&cmd.as_str()) {
        eprintln!("{USAGE}");
        return Err(());
    }
    let ir = compile(file, &o, cmd == "review")?;
    if cmd == "review" {
        return Ok(0);
    }
    if o.emit_llvm {
        print!("{ir}");
        return Ok(0);
    }
    match cmd.as_str() {
        "check" => Ok(0),
        "build" => {
            let out = o.out.clone().unwrap_or_else(|| PathBuf::from(file).with_extension(""));
            if out == Path::new(file) {
                eprintln!("sloop: output would overwrite the source file, use -o");
                return Err(());
            }
            clang(&ir, &out, &o)?;
            Ok(0)
        }
        _ => {
            // a fresh private directory, so nobody can plant the file
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let dir = std::env::temp_dir().join(format!("sloop-{}-{nanos}", std::process::id()));
            std::fs::create_dir(&dir).map_err(|e| eprintln!("sloop: {e}"))?;
            let bin = dir.join("prog");
            let result = clang(&ir, &bin, &o).and_then(|()| {
                Command::new(&bin).status().map_err(|e| eprintln!("sloop: {e}"))
            });
            let _ = std::fs::remove_dir_all(&dir);
            Ok(result?.code().unwrap_or(1) as u8)
        }
    }
}

fn main() -> ExitCode {
    run().map_or(ExitCode::FAILURE, ExitCode::from)
}
