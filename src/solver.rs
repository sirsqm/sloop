//! One long-running Z3 process plus an on-disk cache of successful proofs.

use crate::Error;
use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

const STRATEGIES: [&str; 2] = ["(check-sat-using smt)", "(check-sat)"];

pub struct Solver {
    /// Z3, its input and the lines it prints (read by a helper thread).
    proc: Option<(Child, ChildStdin, Receiver<String>)>,
    cache: HashSet<String>,
    file: Option<PathBuf>,
    new: Vec<String>,
}

fn key(query: &str) -> String {
    let mut a = DefaultHasher::new();
    query.hash(&mut a);
    let mut b = DefaultHasher::new();
    (0x5100_9u64, query.len(), query).hash(&mut b);
    format!("{:016x}{:016x}", a.finish(), b.finish())
}

/// The cache lives in the user's own cache directory, never next to the source:
/// a cache file shipped with a project could otherwise remove runtime checks.
fn cache_file() -> Option<PathBuf> {
    let base = std::env::var_os("SLOOP_CACHE")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("XDG_CACHE_HOME").map(|d| PathBuf::from(d).join("sloop")))
        .or_else(|| std::env::var_os("HOME").map(|d| PathBuf::from(d).join(".cache/sloop")))?;
    Some(base.join("proofs-v1"))
}

impl Solver {
    pub fn new(use_cache: bool) -> Self {
        let file = if use_cache { cache_file() } else { None };
        let cache = file
            .as_ref()
            .and_then(|f| std::fs::read_to_string(f).ok())
            .map(|s| s.lines().map(str::to_string).collect())
            .unwrap_or_default();
        Solver { proc: None, cache, file, new: Vec::new() }
    }

    /// True only for a clear "unsat". "unknown" and timeouts are not proofs.
    pub fn unsat(&mut self, query: &str) -> Result<bool, Error> {
        let k = key(query);
        if self.cache.contains(&k) {
            return Ok(true);
        }
        // Neither Z3 strategy wins everywhere. The `smt` tactic settles some
        // nonlinear goals instantly on which the default gives up.
        let mut proven = false;
        for check in STRATEGIES {
            let attempt = query.replace("(check-sat)", check);
            match self.ask(&attempt, true)? {
                Some(a) if a == ["unsat"] => proven = true,
                Some(a) if a != ["sat"] => continue,
                None => continue,
                _ => {}
            }
            break;
        }
        if proven {
            self.cache.insert(k.clone());
            self.new.push(k);
        }
        Ok(proven)
    }

    /// Sends commands to Z3 and returns its lines, or None if it had to be killed.
    /// Without `fresh` the previous query stays loaded.
    fn ask(&mut self, query: &str, fresh: bool) -> Result<Option<Vec<String>>, Error> {
        let io = |e: std::io::Error| Error::new(0, format!("Z3: {e}"));
        if self.proc.is_none() {
            let mut child = Command::new(std::env::var("SLOOP_Z3").unwrap_or_else(|_| "z3".into()))
                .args(["-in", "-smt2"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| Error::new(0, format!("could not start Z3 ({e}). Install z3 or use --no-verify.")))?;
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            let (send, lines) = channel();
            std::thread::spawn(move || {
                for line in stdout.lines().map_while(Result::ok) {
                    if send.send(line).is_err() {
                        break;
                    }
                }
            });
            self.proc = Some((child, stdin, lines));
        }
        let (child, stdin, lines) = self.proc.as_mut().unwrap();
        // Time limit per obligation in milliseconds. A timeout only means "not proven".
        let limit: u64 = std::env::var("SLOOP_TIMEOUT").ok().and_then(|v| v.parse().ok()).unwrap_or(5000);
        let reset = if fresh { format!("(reset)\n(set-option :timeout {limit})\n") } else { String::new() };
        write!(stdin, "{reset}{query}(echo \"sloop-done\")\n").map_err(io)?;
        stdin.flush().map_err(io)?;
        // Z3 does not always honor its own limit, so enforce one from outside.
        let deadline = Instant::now() + Duration::from_millis(limit + 1000);
        let mut answer = Vec::new();
        loop {
            match lines.recv_timeout(deadline.saturating_duration_since(Instant::now())) {
                Ok(line) if line.trim() == "sloop-done" => break,
                Ok(line) => answer.push(line.trim().to_string()),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    self.proc = None;
                    return Ok(None);
                }
                Err(_) => return Err(Error::new(0, "Z3 exited unexpectedly")),
            }
        }
        if answer.iter().any(|l| l.starts_with("(error")) {
            return Err(Error::new(0, format!("internal error in SMT query: {}", answer.join(" "))));
        }
        Ok(Some(answer))
    }

    /// If `query` is satisfiable, the values of `terms` in one solution.
    pub fn model(&mut self, query: &str, terms: &[String]) -> Result<Option<Vec<String>>, Error> {
        let mut sat = false;
        for check in STRATEGIES {
            if self.ask(&query.replace("(check-sat)", check), true)?.is_some_and(|a| a == ["sat"]) {
                sat = true;
                break;
            }
        }
        if !sat {
            return Ok(None);
        }
        let mut values = Vec::new();
        for t in terms {
            let Some(a) = self.ask(&format!("(get-value ({t}))\n"), false)? else { return Ok(None) };
            // The answer has the form ((term value)).
            let text = a.join(" ");
            let Some(rest) = text.strip_prefix("((").and_then(|r| r.strip_suffix("))")) else { return Ok(None) };
            let Some(v) = rest.strip_prefix(t.as_str()) else { return Ok(None) };
            let v = v.trim();
            values.push(match v.strip_prefix("(- ").and_then(|n| n.strip_suffix(')')) {
                Some(n) => format!("-{n}"),
                None => v.to_string(),
            });
        }
        Ok(Some(values))
    }
}


impl Drop for Solver {
    fn drop(&mut self) {
        if let (Some(f), false) = (&self.file, self.new.is_empty()) {
            // The cache is optional, so errors are ignored.
            if let Some(dir) = f.parent() {
                let _ = std::fs::create_dir_all(dir);
            }
            if let Ok(mut out) = std::fs::OpenOptions::new().create(true).append(true).open(f) {
                let _ = out.write_all((self.new.join("\n") + "\n").as_bytes());
            }
        }
        if let Some((mut child, stdin, _)) = self.proc.take() {
            drop(stdin);
            let _ = child.wait();
        }
    }
}
