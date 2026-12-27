# Sloop

Liest sich wie Python, kompiliert nativ über LLVM und prüft Verträge mit Z3.
Gedacht für Code, den KI schreibt und Menschen prüfen.

> **Stand: 0.1, ein früher Prototyp.** Nicht für echte Anwendungen.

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

## Die Idee: Beweise machen den Code schneller

Jeder Index, jede Rechnung und jeder Vertrag ist eine Pflicht.

- **Bewiesen:** keine Prüfung zur Laufzeit, LLVM darf stärker optimieren.
- **Nicht bewiesen:** Warnung und Laufzeitprüfung. Mit `--strict` ein Fehler.

Messung mit `sh bench/run.sh` (Summe über 4096 Zahlen, 200 000-mal, Intel Xeon 2,1 GHz, Clang 18, `-O3 -march=native`):

| Variante | Zeit |
|---|---|
| C ohne Prüfungen | 0,05 s |
| Sloop, bewiesen | 0,05 s |
| Sloop, alles zur Laufzeit geprüft (`--no-verify`) | 0,93 s |

Das ist **ein** kleiner Benchmark, der die Vektorisierung in den Vordergrund stellt.
Er sagt nicht, dass Sloop allgemein so schnell wie C ist. Ein Vergleich mit Rust fehlt noch.

## Loslegen

Benötigt: Rust, `clang` und `z3` (Ubuntu: `apt install clang z3`). Getestet nur unter Linux.

```sh
cargo build --release
target/release/sloop run examples/maximum.sloop
target/release/sloop build examples/maximum.sloop --release -o maximum
target/release/sloop check examples/maximum.sloop --strict --json
cargo test --release
```

## Sprache

| | |
|---|---|
| Typen | `i64`, `bool`, `list[i64]`, `mut list[i64]` |
| Listen anlegen | `xs = [1, 2, 3]`, `xs = zeros(n)` (nur direkt im Funktionsrumpf) |
| Ablauf | `if` / `elif` / `else`, `while`, `for i in range(a, b)`, `return` |
| Rechnen | `+ - * // %` (abrunden wie in Python), Vergleiche auch verkettet |
| Verträge | `requires`, `ensures`, `invariant`, `assert`, `result`, `all(... for i in range(...))` |
| Effekte | `uses io` ist nötig für `print`, auch indirekt |

In Verträgen wird mit unbegrenzten ganzen Zahlen gerechnet, im Code mit `i64`.

## Aufbau

`lexer.rs` → `parser.rs` → `check.rs` (Typen, Effekte) → `verify.rs` (Z3) → `codegen.rs` (LLVM IR) → `clang`

## Grenzen

- Keine Kommazahlen, Texte, Structs, Module oder Importe. Listen können nicht zurückgegeben werden.
- Kein `for x in xs`, kein explizites SIMD, keine Parallelität, kein `refines`.
- Capabilities gibt es noch nicht, der einzige Effekt ist `io`.
- Schwierige Verträge kann Z3 oft nicht beweisen (Zeitlimit 5 s pro Pflicht).
- Jede Pflicht startet Z3 neu und nichts wird zwischengespeichert: große Programme kompilieren langsam.
- Es wird nicht bewiesen, dass Funktionen enden. `ensures` gilt nur, wenn sie zurückkehren.
- Zu tiefe Rekursion stürzt ab.
- Der Compiler selbst ist nicht formal verifiziert. Ein Fehler in ihm kann eine nötige Prüfung entfernen.
- Wer Sloop-Funktionen aus C aufruft, muss `requires` selbst einhalten und darf veränderbare
  Listen nicht überlappend übergeben. Sonst ist das Verhalten undefiniert.

## Als Nächstes

1. Z3 nur einmal starten und Ergebnisse zwischenspeichern
2. `for x in xs`, `f64`, Structs
3. Weitere Benchmarks, auch gegen Rust
4. `spec fn` / `refines`: einfache Referenz prüft schnelle Version

## Lizenz

MIT
