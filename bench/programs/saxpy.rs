kernel!(f64, f64, f64, |a, b, _n| {
    for (y, x) in b.iter_mut().zip(a) {
        *y = 0.5 * x + *y;
    }
    b[0]
});
