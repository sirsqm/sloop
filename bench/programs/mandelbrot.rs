kernel!(i64, i64, i64, |_a, _b, n| {
    let mut total = 0;
    for py in 0..n {
        for px in 0..n {
            let cx = px as f64 / n as f64 * 3.0 - 2.0;
            let cy = py as f64 / n as f64 * 2.0 - 1.0;
            let (mut x, mut y, mut it) = (0.0f64, 0.0f64, 0);
            while it < 100 && x * x + y * y <= 4.0 {
                let t = x * x - y * y + cx;
                y = 2.0 * x * y + cy;
                x = t;
                it += 1;
            }
            total += it;
        }
    }
    total
});
