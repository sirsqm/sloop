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

`python3 bench/run.py` builds 12 programs in Sloop, C and safe Rust, checks that all
variants return the same result, and prints this table. Time relative to C, lower is better.

| Program | C (ms) | Rust | Sloop | Sloop, all checks | Obligations |
|---|---|---|---|---|---|
| sum | 18.9 | 1.00x | 1.00x | 23.68x | 4 proven |
| dot | 50.4 | 1.00x | 1.00x | 1.00x | 2 proven |
| saxpy | 90.9 | 0.99x | 0.99x | 1.00x | 4 proven |
| matmul | 38.9 | 1.01x | 1.00x | 4.87x | 20 proven |
| prefix_sum | 25.6 | 0.99x | 1.00x | 3.99x | 5 proven |
| insertion_sort | 35.0 | 1.34x | 1.00x | 1.39x | 15 proven |
| binary_search | 132.3 | 0.72x | 0.81x | 0.94x | 15 proven |
| sieve | 76.2 | 1.09x | 1.01x | 1.01x | 10 proven |
| fib | 23.5 | 0.80x | **1.90x** | 1.60x | 7 proven, 1 checked |
| collatz | 67.7 | 1.00x | **1.59x** | 1.72x | 8 proven, 2 checked |
| mandelbrot | 15.2 | 1.00x | 1.05x | 1.06x | 8 proven |
| particle | 92.9 | 1.00x | 1.00x | 1.00x | 1 proven |

**Reading it honestly**

- 9 of 12 programs are within 5% of C. `binary_search` is faster than the C version here.
- `fib` and `collatz` are clearly slower. Each keeps an overflow check that Z3 cannot
  discharge. C and Rust (release mode) simply do not check overflow.
- `fib` with proofs is even slower than with all checks. Runtime checks also tell LLVM
  facts that proofs currently do not pass on. This is an open problem.
- Proofs matter where checks block vectorization (`sum`, `matmul`, `prefix_sum`). In
  floating point loops such as `dot`, checks cost almost nothing.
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

1. Pass proven facts on to LLVM, so proofs never make code slower
2. Lists of structs with a selectable layout
3. Extend the fuzzer to floats, structs and returned lists
4. `spec fn` / `refines`: a simple reference verifies the fast version

## License

MIT
