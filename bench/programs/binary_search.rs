// The same hand-written loop as in C and Sloop, not std's branchless search.
fn contains(a: &[i64], x: i64) -> bool {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo < a.len() && a[lo] == x
}
kernel!(i64, i64, i64, |a, _b, n| (0..n).filter(|q| contains(a, q * 7 % 30011)).count() as i64);
