#!/usr/bin/env python3
"""Differential soundness fuzzer.

Each random program runs twice: with proofs (checks removed where "proven") and
with --no-verify (every check at runtime, the reference). Output, exit code and
failure message must be identical. A difference means a wrong proof or a
compiler bug.

Usage: python3 fuzz/fuzz.py [programs] [first seed]
"""
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import tempfile

SLOOP = pathlib.Path(__file__).resolve().parent.parent / "target/release/sloop"
os.environ.setdefault("SLOOP_TIMEOUT", "200")
EDGE = [0, 1, 2, 3, 5, 7, 100, 2**31, 3037000500, 2**62, 2**63 - 1]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        # Half of the programs are "tame": they rarely trap, so later code runs too.
        self.tame = seed % 4 < 2
        self.n = 0

    def const(self):
        v = self.r.choice(EDGE if self.r.random() < (0.01 if self.tame else 0.15) else EDGE[:6])
        return f"(-{v})" if self.r.random() < 0.25 else str(v)

    def fresh(self, prefix):
        self.n += 1
        return f"{prefix}{self.n}"

    def expr(self, scope, depth=0, spec=False):
        ints, lists = scope["ints"], scope["lists"]
        k = self.r.random()
        if depth > 1 or k < 0.45:
            if ints and self.r.random() < 0.7:
                return self.r.choice(ints)
            return self.const()
        if k < 0.55 and lists:
            xs = self.r.choice(lists)
            if self.r.random() < 0.3 or spec:
                return f"len({xs})"
            if self.tame and self.r.random() < 0.9:
                return f"{xs}[{self.expr(scope, depth + 1)} % len({xs})]"
            return f"{xs}[{self.expr(scope, depth + 1)}]"
        if k < 0.6 and scope["fns"] and not spec:
            f, arity = self.r.choice(scope["fns"])
            return f"{f}({', '.join(self.expr(scope, depth + 1) for _ in range(arity))})"
        op = self.r.choice(["+", "-", "*", "//", "%"])
        if self.tame and op in ("//", "%") and self.r.random() < 0.9:
            return f"({self.expr(scope, depth + 1, spec)} {op} {self.r.choice([1, 2, 3, 7, -2])})"
        return f"({self.expr(scope, depth + 1, spec)} {op} {self.expr(scope, depth + 1, spec)})"

    def cond(self, scope, spec=False):
        op = self.r.choice(["<", "<=", ">", ">=", "==", "!="])
        c = f"{self.expr(scope, 1, spec)} {op} {self.expr(scope, 1, spec)}"
        if self.r.random() < 0.2:
            c = f"{c} {self.r.choice(['and', 'or'])} {self.cond(scope, spec)}"
        return c

    def block(self, scope, indent, depth, size):
        out, pad = [], "    " * indent
        scope = {k: list(v) for k, v in scope.items()}
        for _ in range(self.r.randint(1, size)):
            k = self.r.random()
            if k < 0.2:
                v = self.fresh("v")
                out.append(f"{pad}{v} = {self.expr(scope)}")
                scope["ints"].append(v)
                scope["mutable"].append(v)
            elif k < 0.35 and scope["mutable"]:
                v = self.r.choice(scope["mutable"])
                out.append(f"{pad}{v} {self.r.choice(['=', '+=', '-=', '*='])} {self.expr(scope)}")
            elif k < 0.45 and scope["lists"]:
                xs = self.r.choice(scope["lists"])
                index = self.expr(scope, 1)
                if self.tame:
                    index = f"{index} % len({xs})"
                out.append(f"{pad}{xs}[{index}] = {self.expr(scope)}")
            elif k < 0.58:
                c = self.cond(scope)
                if self.tame:
                    e = self.expr(scope, 1)
                    c = self.r.choice([f"{e} == {e}", f"{e} % 3 < 3", f"{e} // 2 <= {e} or {e} < 0"])
                out.append(f"{pad}assert {c}")
            elif k < 0.68:
                out.append(f"{pad}print({self.expr(scope)})")
            elif k < 0.8 and depth < 2:
                out.append(f"{pad}if {self.cond(scope)}:")
                out += self.block(scope, indent + 1, depth + 1, 3)
                if self.r.random() < 0.5:
                    out.append(f"{pad}else:")
                    out += self.block(scope, indent + 1, depth + 1, 3)
            elif depth < 2:
                i = self.fresh("i")
                out.append(f"{pad}for {i} in range({self.r.randint(0, 2)}, {self.r.randint(0, 5)}):")
                inner = dict(scope, ints=scope["ints"] + [i])
                if self.r.random() < 0.6:
                    out.append(f"{pad}    invariant {self.cond(inner, spec=True)}")
                out += self.block(inner, indent + 1, depth + 1, 3)
            else:
                out.append(f"{pad}print({self.expr(scope)})")
        return out

    def feature(self):
        """A snippet exercising floats, structs, lists of structs, returned lists or spec fns."""
        kind = self.r.choice(["float", "struct", "items", "returned", "spec", "swap", "swap"])
        a, b, c = self.const(), self.const(), self.r.choice([0, 1, 2, 3])
        n = self.fresh("q")
        cmp = self.r.choice(["<", "<=", "==", "!=", ">="])
        if kind == "float":
            x = self.r.choice(["0.0", "-0.0", "1.5", "0.1", "1e308", "3.0"])
            y = self.r.choice(["0.0", "0.2", "2.0", "-1.0", "1e308"])
            op = self.r.choice(["+", "-", "*", "/"])
            return [], [f"{n} = {x} {op} {y}", f"print({n})", f"assert {n} {cmp} {self.r.choice(['0.0', x, y, n])}"]
        if kind == "struct":
            return ["struct S" + n + ":", "    u: i64", "    w: i64"], [
                f"{n} = S{n}({a}, {b})", f"{n}c = {n}", f"{n}.u {self.r.choice(['=', '+=', '*='])} {c}",
                f"if {n}.w > {c}:", f"    {n}.w = {n}.u", f"print({n}.u)", f"print({n}.w)",
                f"assert {n}c.u {cmp} {n}.u"]
        if kind == "items":
            return ["struct E" + n + ":", "    u: i64", "    w: i64"], [
                f"{n} = [E{n}({a}, {b}), E{n}({c}, {c})]", f"for {n}i in range(0, 3):",
                f"    if {n}i < {self.r.choice([2, 2, 2, 3])}:",
                f"        {n}[{n}i].u {self.r.choice(['=', '+=', '-='])} {self.const()}",
                f"    print({n}[{self.r.choice([0, 1])}].u)", f"assert {n}[0].u {cmp} {n}[1].u"]
        if kind == "returned":
            ens = self.r.choice([f"all(result[k] >= {a} for k in range(len(result)))", f"len(result) == {c}",
                                 "len(result) >= 0", f"all(result[k] == k + {a} for k in range(len(result)))"])
            top = ["fn mk" + n + "(m: i64) -> list[i64]:", "    requires 0 <= m <= 4", f"    ensures {ens}",
                   "    r = zeros(m)", "    for k in range(m):", f"        r[k] = k + {a}", "    return r"]
            return top, [f"{n} = mk{n}({c})", f"for {n}v in {n}:", f"    print({n}v)",
                         f"assert len({n}) {cmp} {self.r.choice([c, 0, 2])}"]
        if kind == "swap":
            # A small sort with random mistakes, checked against sortedness and old().
            body = ["    for i in range(len(xs)):"]
            if self.r.random() < 0.7:
                body.append("        invariant all(all(xs[x] <= xs[y] for y in range(x, len(xs))) for x in range(i))")
            body += ["        m = i", f"        for j in range(i + {self.r.choice([1, 1, 1, 2, 0])}, len(xs)):",
                     "            invariant i <= m < len(xs)", "            invariant all(xs[m] <= xs[k] for k in range(i, j))",
                     f"            if xs[j] {self.r.choice(['<', '<', '<=', '>'])} xs[m]:", "                m = j",
                     self.r.choice(["        swap(xs, i, m)"] * 5 + ["        xs[i] = xs[m]", "        swap(xs, 0, m)",
                                    "        swap(xs, i, m + 1)", "        swap(xs, i, m)\n        xs[i] += 0"])]
            ens = self.r.sample([f"ordered{n}(xs)", "permutation(xs, old(xs))", "len(xs) == len(old(xs))",
                                 "all(xs[k] == old(xs)[k] for k in range(len(xs)))"], self.r.randint(1, 2))
            top = [f"spec fn ordered{n}(xs: list[i64]) -> bool:", "    return all(xs[k - 1] <= xs[k] for k in range(1, len(xs)))",
                   f"fn srt{n}(xs: mut list[i64]):"] + [f"    ensures {e}" for e in ens] + body
            values = ", ".join(str(self.r.randint(-3, 3)) for _ in range(self.r.randint(1, 4)))
            return top, [f"{n} = [{values}]", f"srt{n}({n})", f"for {n}v in {n}:", f"    print({n}v)"]
        top = ["spec fn sp" + n + "(k: i64) -> i64:", "    requires 0 <= k <= 8", "    if k == 0:",
               f"        return {c}", f"    return sp{n}(k - 1) * 2 - {self.r.choice([0, 1])}",
               f"fn use{n}(k: i64) -> i64:", "    requires 0 <= k <= 8",
               f"    ensures result {cmp} sp{n}(k)", f"    return k * {self.r.choice([0, 1, 2])} + {c}"]
        return top, [f"print(use{n}({self.r.choice([0, 1, 3, 8])}))"]

    def program(self):
        out, fns = [], []
        for _ in range(self.r.randint(0, 2)):
            name = self.fresh("f")
            params = [self.fresh("p") for _ in range(self.r.randint(1, 2))]
            scope = {"ints": list(params), "mutable": [], "lists": [], "fns": list(fns)}
            out.append(f"fn {name}({', '.join(p + ': i64' for p in params)}) -> i64 uses io:")
            if self.r.random() < 0.5:
                out.append(f"    requires {self.cond(scope, spec=True)}")
            if self.r.random() < 0.6:
                out.append(f"    ensures {self.cond(dict(scope, ints=params + ['result']), spec=True)}")
            out += self.block(scope, 1, 1, 3)
            out.append(f"    return {self.expr(scope)}")
            fns.append((name, len(params)))
        out.append("fn main() uses io:")
        lists = []
        for _ in range(self.r.randint(0, 2)):
            xs = self.fresh("xs")
            out.append(f"    {xs} = [{', '.join(self.const() for _ in range(self.r.randint(1, 4)))}]")
            lists.append(xs)
        if self.r.random() < 0.6:
            for _ in range(self.r.randint(1, 3)):
                top, body = self.feature()
                out = top + out
                out += ["    " + line for line in body]
        out += self.block({"ints": [], "mutable": [], "lists": lists, "fns": fns}, 1, 0, 7)
        return "\n".join(out) + "\n"


def run(path, out, *flags):
    build = subprocess.run([SLOOP, "build", path, "-o", out, *flags], capture_output=True, text=True, timeout=300)
    if build.returncode != 0:
        return None, build.stderr
    p = subprocess.run([out], capture_output=True, text=True, timeout=10)
    return (p.returncode, p.stdout, p.stderr), build.stderr


def one(seed):
    src = Gen(seed).program()
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / "p.sloop"
        path.write_text(src)
        try:
            ref, err = run(path, path.with_name("ref"), "--no-verify")
            if ref is None:
                return "invalid", seed, err, src
            flags = ["--release"] if seed % 2 else []
            got, err = run(path, path.with_name("got"), *flags)
        except subprocess.TimeoutExpired:
            return "timeout", seed, "", src
        if got is None:
            # A contract that is not well-defined is a legitimate rejection.
            return ("rejected" if "not well-defined" in err else "crash"), seed, err, src
        if got != ref:
            return "UNSOUND", seed, f"reference: {ref}\nverified:  {got}", src
        proven = int(err.rsplit("sloop: ", 1)[1].split()[0])
        return ("same-trap" if ref[0] else "same"), seed, proven, src


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    totals, proven, bad = {}, 0, []
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for kind, seed, info, src in pool.map(one, range(first, first + count)):
            totals[kind] = totals.get(kind, 0) + 1
            if kind.startswith("same"):
                proven += info
            if kind in ("UNSOUND", "crash", "invalid"):
                bad.append((kind, seed, info, src))
    print(totals, "proven obligations:", proven)
    for kind, seed, info, src in bad[:3]:
        print(f"--- {kind}, seed {seed}\n{src}\n{info}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
