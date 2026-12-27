kernel!(i64, i64, i64, |a, b, _n| {
    b.copy_from_slice(a);
    for i in 1..b.len() {
        let x = b[i];
        let mut j = i;
        while j > 0 && b[j - 1] > x {
            b[j] = b[j - 1];
            j -= 1;
        }
        b[j] = x;
    }
    b[b.len() / 2]
});
