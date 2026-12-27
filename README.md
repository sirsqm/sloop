# Sloop

Reads like Python, compiles natively through LLVM and verifies contracts with Z3.
Made for code that AI writes and humans review.

> **Status: 0.4, an early prototype.** Not for real applications.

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

## Reviewing code an AI wrote

```sh
sloop review examples/fibonacci.sloop
```

shows the definitions, signatures, effects and contracts, hides every function body,
and marks each thing that was not proven. A `spec fn` is the readable definition of
what is wanted:

```python
spec fn fibonacci(n: i64) -> i64:
    requires 0 <= n <= 90
    if n < 2:
        return n
    return fibonacci(n - 1) + fibonacci(n - 2)

fn fib(n: i64) -> i64:
    requires 0 <= n <= 90
    ensures result == fibonacci(n)
    => proven
```

A `spec fn` takes one `i64` with a fixed range of at most 1001 values. The compiler
evaluates it for the whole range, so the prover needs no induction.

When something cannot be proven, the message shows values that break it:

```
warning: not proven: no overflow; fails for a = 4611686018427387904, b = 1 (checked at runtime)
```

Inside loops these values describe a state the prover cannot rule out. A missing
`invariant` can cause this even if the program never reaches that state.

## Saying what sorting means

A `spec fn` returning `bool` names a condition. `old(xs)` is a list as it was when the
function started, and `permutation(a, b)` means "the same elements in any order".

```python
spec fn sorted(xs: list[i64]) -> bool:
    return all(xs[k - 1] <= xs[k] for k in range(1, len(xs)))

fn sort(xs: mut list[i64]):
    ensures sorted(xs)
    ensures permutation(xs, old(xs))
```

The selection sort in `examples/sort.sloop` is fully proven. Permutation is proven for code
that changes a list only through `swap(xs, i, j)`: swaps keep the elements by construction.
Code that moves elements by assignment (as a classic insertion sort does) cannot be proven
this way; it gets a runtime check that compares sorted copies.

A boolean `spec fn` is one `return` and may use earlier ones, but not itself.

## Rules worth knowing

- **Booleans** are `True` and `False`. `print(x)` takes one `i64`, `f64` or `bool`.
- **Builtins:** `len`, `zeros`, `float`, `swap`, `print`, `range`; in contracts `all`, `old`,
  `permutation`. There is no `min`, `max`, `abs`, `break` or `continue`.
- **Calls** are reasoned about only through `requires` and `ensures`, also recursive ones.
  A caller learns nothing from the body. Lists are passed by name. A function that modifies
  lists is called alone or as `x = f(xs)`.
- **`assert`** is a contract: unbounded integers, and it may help the prover as a hint.
- **Loop invariants** are checked before the first iteration and after every iteration. In
  `for i in range(a, b)` they hold with `i = a` at the start and `i = max(a, b)` at the end,
  so they must make sense for an empty range and an empty list too.
- **A warning with values** (`fails for n = 3`) means the prover found a state that breaks
  the claim. **"could not decide"** means it gave up, which says nothing about whether the
  claim is true. Nonlinear arithmetic is where this happens most.

## Can an AI write it?

One test so far: an AI with only this README and the compiler got 10 tasks with fixed
contracts and wrote bodies and invariants. It fully proved 8. Its failures led to fixes
(a second solver strategy, `assert` semantics, clearer messages); with them a ninth proves.
The open one asks Z3 to match a closed formula against a `spec fn` with 1001 values.
This is one run of one model on small tasks, not a general result.

## Benchmarks

`python3 bench/run.py` builds 13 programs in Sloop, C and safe Rust, checks that all
variants return the same result, and prints this table. Time relative to C, lower is better.
Every variant is built with three code layouts and the median is reported.

| Program | C (ms) | Rust | Sloop | Sloop, all checks | Obligations |
|---|---|---|---|---|---|
| sum | 18.5 | 1.02x | 1.00x | 24.07x | 4 proven |
| dot | 50.1 | 1.00x | 1.00x | 1.01x | 2 proven |
| saxpy | 84.6 | 1.03x | 1.03x | 1.03x | 4 proven |
| matmul | 38.9 | 0.96x | 1.00x | 4.74x | 20 proven |
| prefix_sum | 25.4 | 0.98x | 1.00x | 4.01x | 5 proven |
| insertion_sort | 35.0 | 1.32x | 0.96x | 1.34x | 15 proven |
| binary_search | 129.1 | 0.74x | 0.82x | 0.93x | 15 proven |
| sieve | 76.2 | 1.09x | 1.01x | 0.99x | 10 proven |
| fib | 22.8 | 0.83x | **1.70x** | 1.60x | 7 proven, 1 checked |
| fib_bounded | 21.6 | 0.87x | 0.83x | 1.93x | 8 proven |
| collatz | 67.1 | 1.01x | **1.56x** | 1.66x | 8 proven, 2 checked |
| mandelbrot | 15.1 | 0.99x | 1.05x | 1.06x | 8 proven |
| particle | 92.5 | 1.00x | 1.00x | 1.00x | 1 proven |

**Reading it honestly**

- 11 of 13 programs are at most 5% slower than C. `fib` and `collatz` are clearly behind.
  Values within about 10% move between runs.
- One leftover check can matter a lot. In `fib` the overflow check on the addition stops
  LLVM from turning one of the two recursive calls into a loop. `fib_bounded` is the same
  function with `ensures result == fibonacci(n)`, which lets Z3 rule out overflow, and the gap is gone.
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
fuzzer is evidence, not a proof. It also covers floats, structs, lists of structs, returned lists, spec functions and in-place sorting.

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
| Types | `i64`, `f64`, `bool`, `list[...]` of i64, f64 or structs, `mut list[...]`, structs |
| Creating lists | `xs = [1, 2, 3]`, `xs = zeros(n)`, `xs: list[f64] = zeros(n)` (only directly in the function body); functions may return them |
| Control flow | `if` / `elif` / `else`, `while`, `for i in range(a, b)`, `for x in xs`, `return` |
| Lists | `swap(xs, i, j)`; in contracts `old(xs)` and `permutation(a, b)` (i64) |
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

- No strings, modules or imports. Structs hold only `i64`, `f64`, `bool`. Lists of structs are stored like C arrays.
- No explicit SIMD, no parallelism, no `refines`.
- No capabilities yet; the only effect is `io`.
- Z3 often cannot prove hard contracts (time limit 5 s per obligation).
- Termination is not proven. `ensures` only holds if a function returns.
- Very deep recursion crashes.
- The compiler itself is not formally verified. A bug in it could remove a needed check.
- If you call Sloop functions from C, you must satisfy `requires` yourself and must not pass
  overlapping mutable lists. Otherwise the behavior is undefined.

## Next

1. Lists of structs with a selectable layout (struct of arrays)
2. Proving permutation for code that moves elements by assignment
3. Inductive bounds without a fixed range
4. Modules and calling C libraries

## License

MIT
