#!/usr/bin/env python3
"""Run from the project root: python3 bench/run.py"""
import pathlib
import platform
import subprocess
import tempfile

# name: (element type, result type, len(a), len(b), n, repetitions, value of a[i])
CASES = {
    "sum": ("long", "long", 4096, 1, 0, 100000, "i % 2001 - 1000"),
    "dot": ("double", "double", 4096, 4096, 0, 20000, "(i % 100) * 0.5"),
    "saxpy": ("double", "double", 4096, 4096, 0, 100000, "(i % 100) * 0.5"),
    "matmul": ("double", "double", 2 * 128 * 128, 128 * 128, 128, 100, "(i % 100) * 0.5"),
    "prefix_sum": ("long", "long", 4096, 4096, 0, 20000, "i % 2001 - 1000"),
    "insertion_sort": ("long", "long", 2000, 2000, 0, 100, "(i * 7919) % 2003"),
    "binary_search": ("long", "long", 10000, 1, 100000, 20, "i * 3"),
    "sieve": ("long", "long", 1, 200000, 0, 100, "0"),
    "fib": ("long", "long", 1, 1, 30, 10, "0"),
    "collatz": ("long", "long", 1, 1, 100000, 5, "0"),
    "mandelbrot": ("long", "long", 1, 1, 200, 5, "0"),
    "particle": ("double", "double", 256, 1, 1000, 100, "(i % 100) * 0.5"),
}
ROOT = pathlib.Path(__file__).resolve().parent
SLOOP = ROOT.parent / "target/release/sloop"
CLANG = ["clang", "-O3", "-march=native", "-ffp-contract=off"]


def sh(*args):
    return subprocess.run([str(a) for a in args], check=True, capture_output=True, text=True)


def main():
    sh("cargo", "build", "--release", "--manifest-path", ROOT.parent / "Cargo.toml")
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        out = pathlib.Path(tmp)
        for name, (t, r, na, nb, n, reps, init) in CASES.items():
            src = ROOT / "programs" / name
            proof = sh(SLOOP, "build", f"{src}.sloop", "--release", "-o", out / "proven.o")
            summary = proof.stderr.strip().splitlines()[-1].removeprefix("sloop: ")
            sh(SLOOP, "build", f"{src}.sloop", "--release", "--no-verify", "-o", out / "checked.o")
            sh(*CLANG, "-Dkernel=sl_kernel", "-c", f"{src}.c", "-o", out / "c.o")
            (out / "k.rs").write_text((ROOT / "glue.rs").read_text() + pathlib.Path(f"{src}.rs").read_text())
            sh("rustc", "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=native",
               "-Cpanic=abort", out / "k.rs", "-o", out / "rust.a")
            times, sums = {}, {}
            for variant, obj in [("c", "c.o"), ("rust", "rust.a"), ("proven", "proven.o"), ("checked", "checked.o")]:
                sh(*CLANG, f"-DT={t}", f"-DR={r}", f"-DNA={na}", f"-DNB={nb}", f"-DN={n}", f"-DREPS={reps}",
                   f"-DINIT_A={init}", ROOT / "harness.c", out / obj, "-o", out / variant, "-lpthread", "-ldl", "-lm")
            # Alternate between the variants so that noise on the machine hits all alike.
            for _ in range(5):
                for variant in ("c", "rust", "proven", "checked"):
                    seconds, checksum = sh(out / variant).stdout.split()
                    times[variant] = min(times.get(variant, 1e9), float(seconds))
                    sums[variant] = checksum
            if len(set(sums.values())) != 1:
                raise SystemExit(f"{name}: results differ: {sums}")
            rows.append((name, times, summary))
            print(name, {k: round(v * 1000, 1) for k, v in times.items()}, summary, flush=True)
    print(f"\n{platform.machine()}, time relative to C (lower is better)\n")
    print("| Program | C (ms) | Rust | Sloop | Sloop, all checks | Obligations |")
    print("|---|---|---|---|---|---|")
    for name, t, summary in rows:
        rel = lambda k: f"{t[k] / t['c']:.2f}x"
        print(f"| {name} | {t['c'] * 1000:.1f} | {rel('rust')} | {rel('proven')} | {rel('checked')} | {summary} |")


if __name__ == "__main__":
    main()
