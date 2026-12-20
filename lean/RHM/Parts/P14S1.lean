import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# RHM-14-1：可換正方形の四隅の交差積

main.tex（7f61b43）L170-173、補題 `expand` の証明中の恒等式。
四隅 `x, xt, xs, xts` での値を `a, b, c, d` とすると、四つの起点から見た
交差積 `(g_t)(g_s)` の和は交代差の平方になる：

  (a-b)(a-c) + (b-a)(b-d) + (c-d)(c-a) + (d-c)(d-b) = (a-b-c+d)².

ここで起点 `x` では `g_t(x) = a - b`, `g_s(x) = a - c`、起点 `xt` では
`g_t = b - a`, `g_s = b - d` など（`g_u(y) = f(y) - f(yu)`）。
平均（1/4 倍）が `(g_t(x) - g_t(xs))² / 4` であることも併記する。
-/

namespace RHM.Parts.P14S1

/-- 四隅の交差積の和は交代差 `a - b - c + d` の平方。 -/
theorem corner_cross_sum (a b c d : ℝ) :
    (a - b) * (a - c) + (b - a) * (b - d) + (c - d) * (c - a) + (d - c) * (d - b)
      = (a - b - c + d) ^ 2 := by
  ring

/-- 同じ量を `g_t(x) - g_t(xs)` の形で書いたもの：`g_t(x) = a - b`、`g_t(xs) = c - d`。 -/
theorem corner_cross_sum_gradDiff (a b c d : ℝ) :
    (a - b) * (a - c) + (b - a) * (b - d) + (c - d) * (c - a) + (d - c) * (d - b)
      = ((a - b) - (c - d)) ^ 2 := by
  ring

/-- 四つの起点で平均すると `(g_t(x) - g_t(xs))² / 4`。 -/
theorem corner_cross_mean (a b c d : ℝ) :
    ((a - b) * (a - c) + (b - a) * (b - d) + (c - d) * (c - a) + (d - c) * (d - b)) / 4
      = ((a - b) - (c - d)) ^ 2 / 4 := by
  rw [corner_cross_sum_gradDiff]

/-- 四隅の交差積の和は非負（失敗しない正方形の寄与が非負であることに使う）。 -/
theorem corner_cross_sum_nonneg (a b c d : ℝ) :
    0 ≤ (a - b) * (a - c) + (b - a) * (b - d) + (c - d) * (c - a) + (d - c) * (d - b) := by
  rw [corner_cross_sum]; positivity

end RHM.Parts.P14S1
