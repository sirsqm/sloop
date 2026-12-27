//! Wichtigster Teil sind die Gegentests: falscher Code darf nie als bewiesen gelten.

use std::path::PathBuf;
use std::process::{Command, Output};

fn sloop(name: &str, src: &str, args: &[&str]) -> Output {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join(format!("{name}.sloop"));
    std::fs::write(&file, src).unwrap();
    Command::new(env!("CARGO_BIN_EXE_sloop"))
        .args(args)
        .arg(&file)
        .output()
        .unwrap()
}

fn main_with(body: &str) -> String {
    format!("fn main() uses io:\n{}", body.lines().map(|l| format!("    {l}\n")).collect::<String>())
}

/// Darf nicht bewiesen werden und muss zur Laufzeit abbrechen.
fn traps(name: &str, src: &str) {
    let strict = sloop(name, src, &["check", "--strict"]);
    assert!(!strict.status.success(), "{name}: fälschlich bewiesen");
    for extra in [&[][..], &["--release"][..], &["--no-verify"][..]] {
        let mut args = vec!["run"];
        args.extend_from_slice(extra);
        let run = sloop(name, src, &args);
        assert_eq!(run.status.code(), Some(101), "{name} {extra:?}: {}", String::from_utf8_lossy(&run.stderr));
    }
}

fn prints(name: &str, src: &str, expected: &str) {
    for extra in [&["--strict"][..], &["--release", "--strict"][..], &["--no-verify"][..]] {
        let mut args = vec!["run"];
        args.extend_from_slice(extra);
        let run = sloop(name, src, &args);
        assert!(run.status.success(), "{name} {extra:?}: {}", String::from_utf8_lossy(&run.stderr));
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{name} {extra:?}");
    }
}

fn rejects(name: &str, src: &str, needle: &str) {
    let out = sloop(name, src, &["check"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{name}: wurde akzeptiert");
    assert!(err.contains(needle), "{name}: {err}");
}

#[test]
fn examples() {
    for (file, out) in [("summe", "10\n"), ("maximum", "9\n"), ("fuellen", "81\n-4\n1\n")] {
        let src = std::fs::read_to_string(format!("examples/{file}.sloop")).unwrap();
        prints(file, &src, out);
    }
}

#[test]
fn overflow() {
    traps("add", &format!("fn f(a: i64) -> i64:\n    return a + 1\n{}", main_with("print(f(9223372036854775807))")));
    traps("mul", &main_with("x = 4000000000\nprint(x * x)"));
    traps("min_div", &main_with("m = -9223372036854775807 - 1\nd = -1\nprint(m // d)"));
}

#[test]
fn bounds_and_division() {
    traps("index", &main_with("xs = [1, 2]\ni = 2\nprint(xs[i])"));
    traps("negative", &main_with("xs = [1, 2]\nprint(xs[-1])"));
    traps("empty", &main_with("xs = zeros(0)\nxs[0] = 1"));
    traps("div0", &main_with("d = 0\nprint(1 // d)"));
    traps("size", &main_with("xs = zeros(-1)"));
}

#[test]
fn wrong_contracts() {
    traps("ensures", &format!("fn f(a: i64) -> i64:\n    ensures result > a\n    return a\n{}", main_with("print(f(1))")));
    traps("requires", &format!("fn f(a: i64):\n    requires a > 0\n    assert a > 0\n{}", main_with("f(0)")));
    traps("inv_entry", &main_with("x = 0\nwhile x < 3:\n    invariant x > 0\n    x += 1"));
    traps("inv_keep", &main_with("x = 0\nwhile x < 3:\n    invariant x < 2\n    x += 1"));
    traps("all", "fn f(xs: list[i64]):\n    ensures all(xs[k] > 0 for k in range(len(xs)))\n    return\nfn main() uses io:\n    a = [1, 0]\n    f(a)\n");
}

/// Stellen, an denen ein Prüfer leicht altes Wissen behält.
#[test]
fn stale_knowledge() {
    traps("after_loop", &main_with("x = 0\nfor i in range(3):\n    x += 1\nassert x == 0"));
    traps("after_if", &main_with("x = 0\nc = 1\nif c > 0:\n    x = 5\nassert x == 0"));
    traps("after_store", &main_with("xs = [1]\nxs[0] = 2\nassert xs[0] == 1"));
    traps(
        "after_call",
        "fn set(xs: mut list[i64]):\n    requires len(xs) > 0\n    xs[0] = 7\nfn main() uses io:\n    a = [1]\n    set(a)\n    assert a[0] == 1\n",
    );
    traps("short_circuit", &main_with("xs = [1]\ni = 5\nb = i < 1 and xs[i] > 0\nprint(xs[i])"));
    traps("empty_range", &main_with("n = 0\nfor i in range(5, 2):\n    n = 1\nassert n == 1"));
}

#[test]
fn proofs_that_must_work() {
    prints(
        "branches",
        "fn betrag(a: i64) -> i64:\n    requires a > -1000\n    ensures result >= 0\n    if a < 0:\n        return -a\n    else:\n        return a\nfn main() uses io:\n    print(betrag(-3))\n",
        "3\n",
    );
    prints(
        "floor",
        &main_with("print(7 // -2)\nprint(7 % -2)\nassert 7 // -2 == -4\nassert -7 % -2 == -1"),
        "-4\n-1\n",
    );
}

#[test]
fn static_errors() {
    rejects("effect", "fn f():\n    print(1)\n", "uses io");
    rejects("effect_call", "fn g() uses io:\n    print(1)\nfn f():\n    g()\n", "uses io");
    rejects("immutable", "fn f(xs: list[i64]):\n    xs[0] = 1\n", "nicht 'mut'");
    rejects("alias", "fn f(a: mut list[i64], b: list[i64]):\n    return\nfn g(x: mut list[i64]):\n    f(x, x)\n", "zweites Mal");
    rejects("types", "fn f() -> i64:\n    return True\n", "erwartet");
    rejects("missing_return", "fn f(a: i64) -> i64:\n    if a > 0:\n        return 1\n", "nicht auf jedem Weg");
    rejects("bad_spec", "fn f(xs: list[i64]):\n    requires xs[0] > 0\n    return\n", "wohldefiniert");
}
