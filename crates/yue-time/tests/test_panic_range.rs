//! `Rational::new` 不可表示输入必须明确 panic 的回归测试。

use yue_time::Rational;
#[test]
#[should_panic(expected = "rational out of i64 range")]
fn rational_min_over_negative_one_is_unrepresentable() {
    let _ = Rational::new(i64::MIN, -1);
}
#[test]
#[should_panic(expected = "rational out of i64 range")]
fn rational_den_min_is_unrepresentable() {
    let _ = Rational::new(1, i64::MIN);
}
