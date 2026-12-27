//! `sloop review`: what a human has to read. Spec functions, signatures,
//! effects and contracts, plus everything that was not proven. No bodies.

use crate::ast::Program;

pub fn render(src: &str, program: &Program, unproven: &[(usize, String)]) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let line = |n: usize| lines.get(n.wrapping_sub(1)).copied().unwrap_or("");
    // Where each top level item starts, to know which lines belong to it.
    let mut starts: Vec<usize> = program.fns.iter().chain(&program.specs).map(|f| f.line).collect();
    starts.extend(program.structs.iter().map(|s| s.line));
    starts.extend(program.predicates.iter().map(|p| p.line));
    starts.sort_unstable();
    let end = |start: usize| starts.iter().find(|s| **s > start).map_or(lines.len() + 1, |s| *s);
    let block = |start: usize| {
        let mut out = String::new();
        for n in start..end(start) {
            let l = line(n);
            if !l.trim().is_empty() && !l.trim_start().starts_with('#') {
                out.push_str(l);
                out.push('\n');
            }
        }
        out
    };

    let mut out = String::new();
    // Definitions are part of what is being claimed, so they are shown in full.
    for s in &program.structs {
        out.push_str(&block(s.line));
        out.push('\n');
    }
    for f in program.specs.iter().chain(&program.predicates) {
        out.push_str(&block(f.line));
        out.push('\n');
    }
    for f in &program.fns {
        out.push_str(line(f.line));
        out.push('\n');
        for e in f.requires.iter().chain(&f.ensures) {
            // A contract may span several lines inside brackets.
            let mut n = e.line;
            let mut depth = 0i32;
            loop {
                let l = line(n);
                out.push_str(l);
                out.push('\n');
                let code = l.split('#').next().unwrap_or("");
                depth += code.matches(['(', '[']).count() as i32 - code.matches([')', ']']).count() as i32;
                n += 1;
                if depth <= 0 || n > lines.len() {
                    break;
                }
            }
        }
        let open: Vec<_> = unproven.iter().filter(|(l, _)| (f.line..end(f.line)).contains(l)).collect();
        if open.is_empty() {
            out.push_str("    => proven\n\n");
        } else {
            for (l, what) in open {
                out.push_str(&format!("    => NOT PROVEN, line {l} `{}`: {what}\n", line(*l).trim()));
            }
            out.push('\n');
        }
    }
    out
}
