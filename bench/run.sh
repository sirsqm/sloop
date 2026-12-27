#!/bin/sh
# Aufruf aus dem Projektordner: sh bench/run.sh
set -e
cargo build --release --quiet
mkdir -p bench/out
S=target/release/sloop
$S build bench/summe.sloop --release --strict -o bench/out/proven.o
$S build bench/summe.sloop --release --no-verify -o bench/out/checked.o
clang -O3 -march=native -c bench/summe.c -o bench/out/c.o
for v in c proven checked; do
    clang -O3 -march=native bench/harness.c bench/out/$v.o -o bench/out/$v
    printf '%-8s ' "$v"
    bench/out/$v
done
