import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace RHM

/-- Combine the two finite counts of the complete three-seat orbit.
The normalization is by NS/2. -/
theorem seat_lower_of_two_counts {u T Z a b : ℝ} (hu : 1 / 2 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lower : u ^ 4 - a ≤ T) (upper : T ≤ u ^ 2 * Z + b) :
    u ^ 2 - 4 * (a + b) ≤ Z := by
  by_contra! h
  have hsq : 1 / 4 ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 1/2)]
  have hm := mul_lt_mul_of_pos_left h (show 0 < u ^ 2 by linarith)
  nlinarith [mul_nonneg (show 0 ≤ u ^ 2 - 1/4 by linarith) (add_nonneg ha hb)]

/-- Combine the seat estimate and the signed shared-block error
in units of NS/2. -/
theorem gap_lower_of_seat_shared {u Z E a b : ℝ} (hu : 0 ≤ u)
    (seat : u ^ 2 - a ≤ Z) (shared : u * Z - b ≤ E) :
    u ^ 3 - u * a - b ≤ E := by
  nlinarith [mul_le_mul_of_nonneg_left seat hu]

end RHM
