import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# RHM-11-1: cost identity for the diameter induction

`main.tex`, proof of the connectivity proposition (Section 2): normalizing both
endpoints costs at most `2(r-1)d_x` switches, the link child (an `(r-1)`-uniform
family with `d_x` edges) costs `(r-1)(r-2)d_x`, and the child avoiding `x`
(`m - d_x` edges) costs `r(r-1)(m-d_x)`. The sum is `r(r-1)m`.
Everything here is natural-number arithmetic with truncated subtraction.
-/
namespace RHM

/-- The three costs sum to `r(r-1)m`, for `r ≥ 2` and `x ≤ m` in `ℕ`. -/
theorem diameter_cost_sum {r m x : ℕ} (hr : 2 ≤ r) (hx : x ≤ m) :
    2 * (r - 1) * x + (r - 1) * (r - 2) * x + r * (r - 1) * (m - x) = r * (r - 1) * m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  have h1 : 2 + s - 1 = s + 1 := by omega
  have h2 : 2 + s - 2 = s := by omega
  rw [h1, h2, Nat.add_sub_cancel_left]
  ring

/-- The same identity without `2 ≤ r`: for `r ≤ 1` both sides vanish in `ℕ`. -/
theorem diameter_cost_sum' {r m x : ℕ} (hx : x ≤ m) :
    2 * (r - 1) * x + (r - 1) * (r - 2) * x + r * (r - 1) * (m - x) = r * (r - 1) * m := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · have : r - 1 = 0 := by omega
    simp [this]
  · exact diameter_cost_sum hr hx

/-- Inductive form used by the diameter bound: if normalization costs at most
`2(r-1)x` and the children have diameters at most `(r-1)(r-2)x` and
`r(r-1)(m-x)`, the total is at most `r(r-1)m`. -/
theorem diameter_cost_le {r m x a b c : ℕ} (hx : x ≤ m)
    (ha : a ≤ 2 * (r - 1) * x) (hb : b ≤ (r - 1) * (r - 2) * x)
    (hc : c ≤ r * (r - 1) * (m - x)) :
    a + b + c ≤ r * (r - 1) * m := by
  have := diameter_cost_sum' (r := r) hx
  omega

end RHM
