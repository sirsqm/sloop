# Sloop

Reads like Python, compiles natively through LLVM and verifies contracts with Z3.
Made for code that AI writes and humans review.

> **Status: 0.1, an early prototype.** Not for real applications.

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

Measured with `sh bench/run.sh` (sum over 4096 numbers, 200,000 times, Intel Xeon 2.1 GHz, Clang 18, `-O3 -march=native`):

| Variant | Time |
|---|---|
| C without checks | 0.05 s |
| Sloop, proven | 0.05 s |
| Sloop, everything checked at runtime (`--no-verify`) | 0.93 s |

This is **one** small benchmark that puts vectorization in the spotlight.
It does not show that Sloop is as fast as C in general. A comparison with Rust is still missing.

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
| Types | `i64`, `bool`, `list[i64]`, `mut list[i64]` |
| Creating lists | `xs = [1, 2, 3]`, `xs = zeros(n)` (only directly in the function body) |
| Control flow | `if` / `elif` / `else`, `while`, `for i in range(a, b)`, `return` |
| Arithmetic | `+ - * // %` (floor division as in Python), comparisons may be chained |
| Contracts | `requires`, `ensures`, `invariant`, `assert`, `result`, `all(... for i in range(...))` |
| Effects | `uses io` is required for `print`, also indirectly |

Contracts use unbounded integers, code uses `i64`.

## Architecture

`lexer.rs` → `parser.rs` → `check.rs` (types, effects) → `verify.rs` (Z3) → `codegen.rs` (LLVM IR) → `clang`

## Limitations

- No floating point, strings, structs, modules or imports. Lists cannot be returned.
- No `for x in xs`, no explicit SIMD, no parallelism, no `refines`.
- No capabilities yet; the only effect is `io`.
- Z3 often cannot prove hard contracts (time limit 5 s per obligation).
- Every obligation starts a new Z3 process and nothing is cached: large programs compile slowly.
- Termination is not proven. `ensures` only holds if a function returns.
- Very deep recursion crashes.
- The compiler itself is not formally verified. A bug in it could remove a needed check.
- If you call Sloop functions from C, you must satisfy `requires` yourself and must not pass
  overlapping mutable lists. Otherwise the behavior is undefined.

## Next

1. Start Z3 only once and cache results
2. `for x in xs`, `f64`, structs
3. More benchmarks, also against Rust
4. `spec fn` / `refines`: a simple reference verifies the fast version

## License

MIT
