static long fib(long n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
long kernel(const long *a, long na, long *b, long nb, long n) { return fib(n); }
