//! Splits the source into tokens, including Python-style indentation.

#[derive(Clone, PartialEq, Debug)]
pub enum Tok {
    Int(i64),
    Float(f64),
    Ident(String),
    Sym(&'static str),
    Newline,
    Indent,
    Dedent,
    Eof,
}

const SYMBOLS: &[&str] = &[
    "->", "==", "!=", "<=", ">=", "+=", "-=", "*=", "//", "(", ")", "[", "]", ",", ":", "+", "-",
    "*", "%", "=", "<", ">", "/", ".",
];

pub fn lex(src: &str) -> Result<Vec<(Tok, usize)>, (usize, String)> {
    let mut out = Vec::new();
    let mut indents = vec![0usize];
    let mut depth = 0usize; // open brackets
    let mut line_no = 0;
    for (n, line) in src.lines().enumerate() {
        line_no = n + 1;
        let code = line.split('#').next().unwrap_or("");
        if code.trim().is_empty() {
            continue;
        }
        if depth == 0 {
            let indent = code.len() - code.trim_start_matches(' ').len();
            if code[indent..].starts_with('\t') {
                return Err((line_no, "tabs are not allowed, use spaces".into()));
            }
            if indent > *indents.last().unwrap() {
                indents.push(indent);
                out.push((Tok::Indent, line_no));
            }
            while indent < *indents.last().unwrap() {
                indents.pop();
                out.push((Tok::Dedent, line_no));
            }
            if indent != *indents.last().unwrap() {
                return Err((line_no, "indentation does not match any block".into()));
            }
        }
        let mut rest = code.trim();
        while !rest.is_empty() {
            let c = rest.chars().next().unwrap();
            if c.is_whitespace() {
                rest = &rest[c.len_utf8()..];
            } else if c.is_ascii_digit() {
                let digits = |from: usize| {
                    rest[from..]
                        .find(|c: char| !(c.is_ascii_digit() || c == '_'))
                        .map_or(rest.len(), |n| from + n)
                };
                let mut end = digits(0);
                let mut float = false;
                let b = rest.as_bytes();
                if b.get(end) == Some(&b'.') && b.get(end + 1).is_some_and(u8::is_ascii_digit) {
                    float = true;
                    end = digits(end + 1);
                }
                if matches!(b.get(end), Some(b'e' | b'E')) {
                    let sign = usize::from(matches!(b.get(end + 1), Some(b'+' | b'-')));
                    if b.get(end + 1 + sign).is_some_and(u8::is_ascii_digit) {
                        float = true;
                        end = digits(end + 1 + sign);
                    }
                }
                let text = rest[..end].replace('_', "");
                let tok = if float {
                    text.parse().ok().filter(|v: &f64| v.is_finite()).map(Tok::Float)
                } else {
                    text.parse().ok().map(Tok::Int)
                };
                let tok = tok.ok_or_else(|| (line_no, format!("number {text} is out of range")))?;
                out.push((tok, line_no));
                rest = &rest[end..];
            } else if c.is_ascii_alphabetic() || c == '_' {
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .unwrap_or(rest.len());
                out.push((Tok::Ident(rest[..end].to_string()), line_no));
                rest = &rest[end..];
            } else if let Some(s) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                match *s {
                    "(" | "[" => depth += 1,
                    ")" | "]" => depth = depth.saturating_sub(1),
                    _ => {}
                }
                out.push((Tok::Sym(s), line_no));
                rest = &rest[s.len()..];
            } else {
                return Err((line_no, format!("unknown character '{c}'")));
            }
        }
        if depth == 0 {
            out.push((Tok::Newline, line_no));
        }
    }
    while indents.len() > 1 {
        indents.pop();
        out.push((Tok::Dedent, line_no));
    }
    out.push((Tok::Eof, line_no));
    Ok(out)
}
