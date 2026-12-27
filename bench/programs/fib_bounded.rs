fn fib(n: i64) -> i64 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}
kernel!(i64, i64, i64, |_a, _b, n| fib(n));
