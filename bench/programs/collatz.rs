kernel!(i64, i64, i64, |_a, _b, n| {
    let mut best = 0;
    for start in 1..n {
        let (mut x, mut steps) = (start, 0);
        while x != 1 {
            x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 };
            steps += 1;
        }
        best = best.max(steps);
    }
    best
});
