//! Zerlegt den Quelltext in Token, inklusive Einrückung wie in Python.

#[derive(Clone, PartialEq, Debug)]
pub enum Tok {
    Int(i64),
    Ident(String),
    Sym(&'static str),
    Newline,
    Indent,
    Dedent,
    Eof,
}

const SYMBOLS: &[&str] = &[
    "->", "==", "!=", "<=", ">=", "+=", "-=", "*=", "//", "(", ")", "[", "]", ",", ":", "+", "-",
    "*", "%", "=", "<", ">",
];

pub fn lex(src: &str) -> Result<Vec<(Tok, usize)>, (usize, String)> {
    let mut out = Vec::new();
    let mut indents = vec![0usize];
    let mut depth = 0usize; // offene Klammern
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
                return Err((line_no, "Tabs sind nicht erlaubt, nutze Leerzeichen".into()));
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
                return Err((line_no, "Einrückung passt zu keinem Block".into()));
            }
        }
        let mut rest = code.trim();
        while !rest.is_empty() {
            let c = rest.chars().next().unwrap();
            if c.is_whitespace() {
                rest = &rest[c.len_utf8()..];
            } else if c.is_ascii_digit() {
                let end = rest
                    .find(|c: char| !(c.is_ascii_digit() || c == '_'))
                    .unwrap_or(rest.len());
                let text = rest[..end].replace('_', "");
                let v = text
                    .parse()
                    .map_err(|_| (line_no, format!("Zahl {text} passt nicht in i64")))?;
                out.push((Tok::Int(v), line_no));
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
                return Err((line_no, format!("unbekanntes Zeichen '{c}'")));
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
