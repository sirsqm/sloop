kernel!(f64, f64, f64, |a, b, n| {
    let n = n as usize;
    let (x, y) = a.split_at(n * n);
    for (row, xr) in b.chunks_exact_mut(n).zip(x.chunks_exact(n)) {
        row.fill(0.0);
        for (&v, yr) in xr.iter().zip(y.chunks_exact(n)) {
            for (o, &w) in row.iter_mut().zip(yr) {
                *o += v * w;
            }
        }
    }
    b[n * n - 1]
});
