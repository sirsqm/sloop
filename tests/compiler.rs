//! The most important part are the negative tests: wrong code must never count as proven.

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

/// Must not be proven and must abort at runtime.
fn traps(name: &str, src: &str) {
    let strict = sloop(name, src, &["check", "--strict"]);
    assert!(!strict.status.success(), "{name}: wrongly proven");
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
    assert!(!out.status.success(), "{name}: was accepted");
    assert!(err.contains(needle), "{name}: {err}");
}

#[test]
fn examples() {
    for (file, out) in [("sum", "10\n"), ("maximum", "9\n"), ("squares", "81\n-4\n1\n")] {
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

/// Places where a verifier easily keeps stale knowledge.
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
        "fn abs_value(a: i64) -> i64:\n    requires a > -1000\n    ensures result >= 0\n    if a < 0:\n        return -a\n    else:\n        return a\nfn main() uses io:\n    print(abs_value(-3))\n",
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
    rejects("immutable", "fn f(xs: list[i64]):\n    xs[0] = 1\n", "not 'mut'");
    rejects("alias", "fn f(a: mut list[i64], b: list[i64]):\n    return\nfn g(x: mut list[i64]):\n    f(x, x)\n", "a second time");
    rejects("types", "fn f() -> i64:\n    return True\n", "expected");
    rejects("missing_return", "fn f(a: i64) -> i64:\n    if a > 0:\n        return 1\n", "on every path");
    rejects("bad_spec", "fn f(xs: list[i64]):\n    requires xs[0] > 0\n    return\n", "well-defined");
}

#[test]
fn floats() {
    prints(
        "float_basics",
        &main_with("x = 1.5\ny = float(3)\nprint(x * y / 2.0)\nassert x + x == 3.0\nprint(0.1 + 0.2 == 0.3)\nprint(1e3)"),
        "2.25\nFalse\n1000\n",
    );
    // NaN is not equal to itself; the verifier must know that.
    traps("nan", &main_with("z = 0.0\nn = z / z\nassert n == n"));
    traps("rounding", &main_with("assert 0.1 + 0.2 == 0.3"));
    traps("negative_zero", &main_with("z = -0.0\nassert 1.0 / z > 0.0"));
}

#[test]
fn structs() {
    let decl = "struct P:\n    x: i64\n    w: f64\n";
    prints(
        "struct_basics",
        &format!("{decl}fn moved(p: P) -> P:\n    requires 0 <= p.x < 100\n    ensures result.x == p.x + 1\n    return P(p.x + 1, p.w)\n{}", main_with("a = P(1, 0.5)\nb = moved(a)\nb.x += 10\nprint(a.x)\nprint(b.x)\nprint(b.w)\nassert b.x == 12")),
        "1\n12\n0.5\n",
    );
    traps("struct_stale", &format!("{decl}{}", main_with("a = P(1, 0.5)\na.x = 2\nassert a.x == 1")));
    traps("struct_copy", &format!("{decl}{}", main_with("a = P(1, 0.5)\nb = a\nb.x = 2\nassert a.x == 2")));
    traps("struct_loop", &format!("{decl}{}", main_with("a = P(0, 0.5)\nfor i in range(3):\n    a.x += 1\nassert a.x == 0")));
    traps("struct_overflow", &format!("{decl}fn f(p: P) -> i64:\n    return p.x + 1\n{}", main_with("print(f(P(9223372036854775807, 0.0)))")));
}

#[test]
fn for_each_and_returned_lists() {
    let make = "fn make(n: i64) -> list[i64]:\n    requires 0 <= n <= 1000\n    ensures len(result) == n\n    ensures all(result[k] == k for k in range(len(result)))\n    xs = zeros(n)\n    for i in range(n):\n        invariant all(xs[k] == k for k in range(i))\n        xs[i] = i\n    return xs\n";
    prints(
        "returned",
        &format!("{make}{}", main_with("a = make(5)\nassert a[4] == 4\nbest = 0\nfor x in a:\n    if x > best:\n        best = x\nprint(best)\nf: list[f64] = [1.5, 2.5]\ns = 0.0\nfor v in f:\n    s += v\nprint(s)")),
        "4\n4\n",
    );
    traps("returned_bounds", &format!("{make}{}", main_with("a = make(5)\nprint(a[5])")));
    traps("returned_contract", "fn one() -> list[i64]:\n    ensures len(result) == 2\n    xs = [1]\n    return xs\nfn main() uses io:\n    a = one()\n");
    traps("each_stale", &main_with("xs = [1, 2]\nlast = 0\nfor x in xs:\n    last = x\nassert last == 0"));
    rejects("return_param", "fn f(xs: list[i64]) -> list[i64]:\n    return xs\n", "created in this function");
    rejects("discard", "fn f() -> list[i64]:\n    a = [1]\n    return a\nfn g():\n    f()\n", "assigned to a new name");
    rejects("shadow", "fn f(xs: list[i64]):\n    x = 1\n    for x in xs:\n        return\n", "already in use");
    rejects("int_float", "fn f() -> f64:\n    return 1 + 1.0\n", "expected i64");
}

/// Found by the fuzzer: the sign hint must not remove the zero check.
#[test]
fn division_by_known_zero() {
    traps("known_zero", &main_with("v = 0\nx = 3 // v"));
    traps("known_zero_mod", &main_with("v = 0\nx = 3 % v"));
}

const TRIANGLE: &str = "spec fn triangle(n: i64) -> i64:\n    requires 0 <= n <= 50\n    if n == 0:\n        return 0\n    return triangle(n - 1) + n\n";

#[test]
fn spec_functions() {
    let good = "fn t(n: i64) -> i64:\n    requires 0 <= n <= 50\n    ensures result == triangle(n)\n    return n * (n + 1) // 2\n";
    prints("spec_good", &format!("{TRIANGLE}{good}{}", main_with("print(t(50))")), "1275\n");
    let wrong = "fn t(n: i64) -> i64:\n    requires 0 <= n <= 50\n    ensures result == triangle(n)\n    return n * n\n";
    traps("spec_wrong", &format!("{TRIANGLE}{wrong}{}", main_with("print(t(3))")));
    rejects("spec_range", &format!("{TRIANGLE}fn f(n: i64):\n    ensures triangle(n) >= 0\n    return\n"), "leave its range");
    rejects("spec_loop", "spec fn f(n: i64) -> i64:\n    requires 0 <= n <= 5\n    return f(n)\n", "does not terminate");
    rejects("spec_outside", "spec fn f(n: i64) -> i64:\n    requires 0 <= n <= 5\n    return f(n - 1)\n", "outside its range");
    rejects("spec_in_code", &format!("{TRIANGLE}{}", main_with("print(triangle(3))")), "only be used in contracts");
}

#[test]
fn struct_lists() {
    let decl = "struct P:\n    x: i64\n    ok: bool\n";
    prints(
        "list_of_structs",
        &format!("{decl}{}", main_with("ps = [P(1, True), P(2, False)]\nps[1].x += 40\np = ps[1]\np.x = 0\nprint(ps[1].x)\nprint(ps[0].ok)\nz: list[P] = zeros(3)\nprint(z[2].x)\nassert ps[1].x == 42")),
        "42\nTrue\n0\n",
    );
    traps("item_stale", &format!("{decl}{}", main_with("ps = [P(1, True)]\nps[0].x = 2\nassert ps[0].x == 1")));
    traps("item_bounds", &format!("{decl}{}", main_with("ps = [P(1, True)]\nps[1].x = 2")));
    traps("item_loop", &format!("{decl}{}", main_with("ps = [P(1, True)]\nfor i in range(3):\n    ps[0].x += 1\nassert ps[0].x == 1")));
}

#[test]
fn counterexamples() {
    let out = sloop("cex", "fn f(a: i64) -> i64:\n    return a + 1\n", &["check", "--no-cache"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("fails for a = 9223372036854775807"), "{err}");
}

#[test]
fn review_hides_bodies_and_shows_gaps() {
    let out = sloop("review", "fn f(a: i64) -> i64:\n    ensures result > a\n    secret = a\n    return secret + 1\n", &["review"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("ensures result > a") && text.contains("NOT PROVEN"), "{text}");
    assert!(!text.contains("secret = a"), "{text}");
}

const SORTED: &str = "spec fn sorted(xs: list[i64]) -> bool:\n    return all(xs[k - 1] <= xs[k] for k in range(1, len(xs)))\n";

#[test]
fn sorting_is_proven() {
    let src = std::fs::read_to_string("examples/sort.sloop").unwrap();
    prints("sort", &src, "1\n2\n5\n5\n9\n");
}

/// Broken "sorts" that must all be caught.
#[test]
fn broken_sorts() {
    let spec = "    ensures sorted(xs)\n    ensures permutation(xs, old(xs))\n";
    let call = "fn main() uses io:\n    a = [3, 2, 1]\n    f(a)\n";
    let case = |name: &str, body: &str| traps(name, &format!("{SORTED}fn f(xs: mut list[i64]):\n{spec}{body}{call}"));
    case("does_nothing", "    return\n");
    // sorted, but the elements are lost
    case("overwrites", "    for i in range(len(xs)):\n        xs[i] = 0\n");
    // same elements, but only partly sorted
    case("one_swap", "    if len(xs) > 1:\n        swap(xs, 0, 1)\n");
    case("duplicates", "    if len(xs) == 3:\n        xs[0] = 1\n        xs[1] = 2\n        xs[2] = 2\n");
    case("swap_out_of_range", "    swap(xs, 0, len(xs))\n");
}

#[test]
fn old_and_permutation() {
    prints(
        "old_values",
        "fn inc(xs: mut list[i64]):\n    requires len(xs) == 2\n    requires all(0 <= xs[k] < 10 for k in range(2))\n    ensures all(xs[k] == old(xs)[k] + 1 for k in range(2))\n    xs[0] += 1\n    xs[1] += 1\nfn main() uses io:\n    a = [1, 2]\n    inc(a)\n    print(a[1])\n",
        "3\n",
    );
    traps("old_wrong", "fn f(xs: mut list[i64]):\n    requires len(xs) == 1\n    ensures xs[0] == old(xs)[0]\n    xs[0] = 7\nfn main() uses io:\n    a = [1]\n    f(a)\n");
    traps("call_loses_elements", &format!("fn zero(xs: mut list[i64]):\n    for i in range(len(xs)):\n        xs[i] = 0\nfn f(xs: mut list[i64]):\n    ensures permutation(xs, old(xs))\n    for r in range(1):\n        zero(xs)\n{}", "fn main() uses io:\n    a = [1]\n    f(a)\n"));
    rejects("old_in_code", "fn f(xs: list[i64]) uses io:\n    print(old(xs)[0])\n", "only allowed in contracts");
    rejects("old_in_requires", "fn f(xs: list[i64]):\n    requires len(old(xs)) > 0\n    return\n", "old(xs)");
    rejects("recursive_predicate", "spec fn p(n: i64) -> bool:\n    return p(n)\nfn f():\n    assert True\n    return\nfn g(n: i64):\n    requires p(n)\n    return\n", "must not call itself");
}

/// A bound variable in a predicate must not capture an argument of the same name.
#[test]
fn predicate_names_do_not_capture() {
    let pred = "spec fn below(xs: list[i64], limit: i64) -> bool:\n    return all(xs[k] < limit for k in range(len(xs)))\n";
    traps("capture", &format!("{pred}fn f(xs: list[i64], k: i64):\n    requires k == 0\n    ensures below(xs, k)\n    return\nfn main() uses io:\n    a = [1]\n    f(a, 0)\n"));
}

/// Cases found by letting an AI write Sloop from the README alone.
#[test]
fn found_by_a_fresh_user() {
    // Z3's default strategy times out on this; the `smt` tactic proves it.
    prints(
        "isqrt",
        "fn isqrt(n: i64) -> i64:\n    requires 0 <= n <= 1000000000000000000\n    ensures result * result <= n < (result + 1) * (result + 1)\n    lo = 0\n    hi = 1000000000\n    while lo < hi:\n        invariant 0 <= lo <= hi <= 1000000000\n        invariant lo * lo <= n\n        invariant n < (hi + 1) * (hi + 1)\n        mid = lo + (hi - lo + 1) // 2\n        if mid * mid <= n:\n            lo = mid\n        else:\n            hi = mid - 1\n    return lo\nfn main() uses io:\n    print(isqrt(99))\n",
        "9\n",
    );
    // assert uses unbounded integers, like every contract.
    prints("assert_math", "fn f(x: i64):\n    requires x > 0\n    assert x * x * x > 0\nfn main() uses io:\n    f(9000000000)\n    print(1)\n", "1\n");
    traps("assert_outside", &main_with("xs = [1]\ni = 3\nassert xs[i] == xs[i]"));
    rejects("lowercase_bool", "fn f():\n    assert true\n", "True and False");
}
