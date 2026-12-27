# Sloop

Reads like Python, compiles natively through LLVM and verifies contracts with Z3.
Made for code that AI writes and humans review.

> **Status: 0.2, an early prototype.** Not for real applications.

```python
fn maximum(xs: list[i64]) -> i64:
    requires len(xs) > 0
    ensures all(xs[k] <= result for k in range(len(xs)))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant all(xs[k] <= best for k in range(i))
        if xs[i] > best:
            best = xs[i]
    return best
```

## The idea: proofs make code faster

Every index, every arithmetic operation and every contract is an obligation.

- **Proven:** no runtime check, and LLVM may optimize harder.
- **Not proven:** a warning and a runtime check. With `--strict` it is an error.

## Benchmarks

`python3 bench/run.py` builds 13 programs in Sloop, C and safe Rust, checks that all
variants return the same result, and prints this table. Time relative to C, lower is better.
Every variant is built with three code layouts and the median is reported.

| Program | C (ms) | Rust | Sloop | Sloop, all checks | Obligations |
|---|---|---|---|---|---|
| sum | 18.5 | 0.99x | 0.99x | 23.31x | 4 proven |
| dot | 49.6 | 0.99x | 1.00x | 1.02x | 2 proven |
| saxpy | 87.3 | 1.02x | 1.03x | 1.04x | 4 proven |
| matmul | 34.7 | 0.99x | 1.12x | 5.14x | 20 proven |
| prefix_sum | 25.4 | 1.00x | 1.00x | 3.86x | 5 proven |
| insertion_sort | 34.1 | 1.37x | 1.02x | 1.42x | 15 proven |
| binary_search | 132.3 | 0.71x | 0.78x | 0.93x | 15 proven |
| sieve | 75.0 | 1.10x | 1.01x | 1.01x | 10 proven |
| fib | 22.9 | 0.83x | **1.70x** | 1.57x | 7 proven, 1 checked |
| fib_bounded | 22.1 | 0.86x | 0.82x | 9.15x | 90 proven |
| collatz | 64.0 | 0.98x | **1.51x** | 1.73x | 8 proven, 2 checked |
| mandelbrot | 14.5 | 1.04x | 1.09x | 1.04x | 8 proven |
| particle | 85.7 | 0.96x | 0.95x | 1.02x | 1 proven |

**Reading it honestly**

- 9 of 13 programs are at most 5% slower than C. `matmul` (12%) and `mandelbrot` (9%) are
  a bit behind, `fib` and `collatz` clearly.
- One leftover check can matter a lot. In `fib` the overflow check on the addition stops
  LLVM from turning one of the two recursive calls into a loop. `fib_bounded` is the same
  function with a longer contract that lets Z3 rule out overflow, and the gap is gone.
  C and Rust (release mode) simply do not check overflow.
- Small differences are noise from code layout. In `fib` the build with 7 of 8 obligations
  proven can be slower than the fully checked one, although its machine code is shorter.
  With another function alignment the order flips.
- Proofs matter most where checks block an optimization (`sum`, `matmul`, `prefix_sum`,
  `fib_bounded`). In floating point loops such as `dot`, checks cost almost nothing.
- These are small kernels written for this project, on one shared cloud machine
  (x86_64, Clang 18, `-O3 -march=native`, C with `-ffp-contract=off`).

## Soundness testing

`python3 fuzz/fuzz.py 2000` generates random programs and runs each with proofs and with
`--no-verify`. Any difference in output, exit code or failure message is a bug. It has
already found one: an optimization removed a needed division-by-zero check. Passing the
fuzzer is evidence, not a proof. It does not generate floats, structs or returned lists yet.

## Getting started

Requires Rust, `clang` and `z3` (Ubuntu: `apt install clang z3`). Only tested on Linux.

```sh
cargo build --release
target/release/sloop run examples/maximum.sloop
target/release/sloop build examples/maximum.sloop --release -o maximum
target/release/sloop check examples/maximum.sloop --strict --json
cargo test --release
```

## Language

| | |
|---|---|
| Types | `i64`, `f64`, `bool`, `list[i64]`, `list[f64]`, `mut list[...]`, structs |
| Creating lists | `xs = [1, 2, 3]`, `xs = zeros(n)`, `xs: list[f64] = zeros(n)` (only directly in the function body); functions may return them |
| Control flow | `if` / `elif` / `else`, `while`, `for i in range(a, b)`, `for x in xs`, `return` |
| Arithmetic | `+ - * // %` on i64 (floor division as in Python), `+ - * /` on f64, `float(i)`, chained comparisons |
| Contracts | `requires`, `ensures`, `invariant`, `assert`, `result`, `all(... for i in range(...))` |
| Effects | `uses io` is required for `print`, also indirectly |

Contracts use unbounded integers, code uses `i64`. `f64` follows IEEE 754 in both.

```python
struct Particle:
    x: f64
    v: f64

fn step(p: Particle, dt: f64) -> Particle:
    v = p.v - p.x * dt
    return Particle(p.x + v * dt, v)
```

## Architecture

`lexer.rs` → `parser.rs` → `check.rs` (types, effects) → `verify.rs` + `solver.rs` (Z3) → `codegen.rs` (LLVM IR) → `clang`

One Z3 process serves all obligations. Successful proofs are cached in `~/.cache/sloop`
(`SLOOP_CACHE` to move it, `--no-cache` to skip it, `SLOOP_TIMEOUT` in ms per obligation).

## Limitations

- No strings, modules or imports. Structs hold only `i64`, `f64`, `bool`; no lists of structs.
- No explicit SIMD, no parallelism, no `refines`.
- No capabilities yet; the only effect is `io`.
- Z3 often cannot prove hard contracts (time limit 5 s per obligation).
- Termination is not proven. `ensures` only holds if a function returns.
- Very deep recursion crashes.
- The compiler itself is not formally verified. A bug in it could remove a needed check.
- If you call Sloop functions from C, you must satisfy `requires` yourself and must not pass
  overlapping mutable lists. Otherwise the behavior is undefined.

## Next

1. A way to state inductive bounds briefly, so that contracts like the one in
   `fib_bounded` are not needed
2. Lists of structs with a selectable layout
3. Extend the fuzzer to floats, structs and returned lists
4. `spec fn` / `refines`: a simple reference verifies the fast version

## License

MIT
