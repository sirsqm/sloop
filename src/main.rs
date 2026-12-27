mod ast;
mod check;
mod codegen;
mod lexer;
mod parser;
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

const USAGE: &str = "Sloop 0.1

  sloop check <datei.sloop>              Typen, Effekte und Verträge prüfen
  sloop run   <datei.sloop>              kompilieren und ausführen
  sloop build <datei.sloop> [-o <ziel>]  nativ kompilieren (ziel.o = nur Objektdatei)

Optionen:
  --release     volle Optimierung (-O3 -march=native)
  --strict      Fehler, wenn etwas nicht bewiesen werden kann
  --no-verify   nicht beweisen, alles zur Laufzeit prüfen
  --emit-llvm   LLVM IR ausgeben
  --json        Meldungen als JSON (für KI-Werkzeuge)";

#[derive(Default)]
struct Opts {
    release: bool,
    strict: bool,
    no_verify: bool,
    emit_llvm: bool,
    json: bool,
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

fn compile(path: &str, o: &Opts) -> Result<String, ()> {
    let fail = |e: Error| say(o, "Fehler", path, e.line, &e.msg);
    let src = std::fs::read_to_string(path).map_err(|e| fail(Error::new(0, e.to_string())))?;
    let toks = lexer::lex(&src).map_err(|(l, m)| fail(Error::new(l, m)))?;
    let fns = parser::Parser::new(toks).program().map_err(fail)?;
    check::check(&fns).map_err(fail)?;
    let report = if o.no_verify {
        verify::Report::default()
    } else {
        verify::verify(&fns).map_err(fail)?
    };
    if !o.no_verify {
        let level = if o.strict { "Fehler" } else { "Warnung" };
        for (line, what) in &report.unproven {
            let tail = if o.strict { "" } else { " (wird zur Laufzeit geprüft)" };
            say(o, level, path, *line, &format!("nicht bewiesen: {what}{tail}"));
        }
        eprintln!("sloop: {} bewiesen, {} nicht bewiesen", report.proven.len(), report.unproven.len());
        if o.strict && !report.unproven.is_empty() {
            return Err(());
        }
    }
    Ok(codegen::emit(&fns, &report.proven))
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
        Ok(_) => Err(eprintln!("sloop: clang ist fehlgeschlagen")),
        Err(e) => Err(eprintln!("sloop: clang konnte nicht gestartet werden: {e}")),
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
            "-o" => o.out = args.next().map(PathBuf::from),
            _ => pos.push(a),
        }
    }
    let [cmd, file] = pos.as_slice() else {
        eprintln!("{USAGE}");
        return Err(());
    };
    if !["check", "run", "build"].contains(&cmd.as_str()) {
        eprintln!("{USAGE}");
        return Err(());
    }
    let ir = compile(file, &o)?;
    if o.emit_llvm {
        print!("{ir}");
        return Ok(0);
    }
    match cmd.as_str() {
        "check" => Ok(0),
        "build" => {
            let out = o.out.clone().unwrap_or_else(|| PathBuf::from(file).with_extension(""));
            if out == Path::new(file) {
                eprintln!("sloop: Ziel wäre die Quelldatei, nutze -o");
                return Err(());
            }
            clang(&ir, &out, &o)?;
            Ok(0)
        }
        _ => {
            // Eigenes, neu angelegtes Verzeichnis, damit niemand die Datei unterschieben kann.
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
