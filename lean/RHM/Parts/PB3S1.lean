import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RHM-B3-1: the energy-weighted spectral average is at least the gap

degrees.tex (7f61b43) L40-47. Decompose the pair vector `T` into components `T_λ` in the
eigenspaces of `𝓛`; the eigenvalues are `λ ≥ 0` and the weights `w_λ = μ‖T_λ‖² ≥ 0`. Then
`μ‖𝓛T‖² = Σ λ² w_λ` and `B₀ = Σ λ w_λ`, the zero mode contributes to neither sum, and

  `Σ_{λ>0} λ² w_λ / Σ_{λ>0} λ w_λ ≥ gap(𝓛)`

because every positive eigenvalue is at least `g = gap(𝓛)`.

Main declarations, over a `Finset` and for `Fintype` indices:
* `mul_sum_le_sum_sq_mul` : `g Σ λ w ≤ Σ λ² w`.
* `le_div_of_sum_pos` : `0 < Σ λ w → g ≤ Σ λ² w / Σ λ w`.
* `sum_filter_pos_mul_eq`, `sum_filter_pos_sq_mul_eq` : dropping the zero mode does not change
  either sum, so the statements also hold with `Σ_{λ>0}` as written in the manuscript.
-/

namespace RHM.Parts.PB3S1

open Finset

variable {ι : Type*}

/-- Termwise inequality: `g λ w ≤ λ² w` when `λ ≥ 0`, `w ≥ 0` and `λ > 0 → g ≤ λ`. -/
theorem mul_mul_le_sq_mul {g l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hg : 0 < l → g ≤ l) :
    g * (l * w) ≤ l ^ 2 * w := by
  rcases hl.eq_or_lt with h | h
  · subst h; simp
  · have hlw : 0 ≤ l * w := mul_nonneg h.le hw
    calc g * (l * w) ≤ l * (l * w) := mul_le_mul_of_nonneg_right (hg h) hlw
      _ = l ^ 2 * w := by ring

/-- **Main inequality.** If every positive eigenvalue is at least `g`, then
`g Σ λ w ≤ Σ λ² w`. No sign condition on `g` is needed. -/
theorem mul_sum_le_sum_sq_mul (s : Finset ι) (lam w : ι → ℝ) (g : ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, 0 < lam i → g ≤ lam i) :
    g * ∑ i ∈ s, lam i * w i ≤ ∑ i ∈ s, lam i ^ 2 * w i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_mul_le_sq_mul (hlam i hi) (hw i hi) (hg i hi)

/-- The denominator `Σ λ w` is nonnegative. -/
theorem sum_mul_nonneg (s : Finset ι) (lam w : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, lam i * w i :=
  sum_nonneg fun i hi => mul_nonneg (hlam i hi) (hw i hi)

/-- **Quotient form.** If `Σ λ w > 0` then `g ≤ Σ λ² w / Σ λ w`. -/
theorem le_div_of_sum_pos (s : Finset ι) (lam w : ι → ℝ) (g : ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, 0 < lam i → g ≤ lam i) (hpos : 0 < ∑ i ∈ s, lam i * w i) :
    g ≤ (∑ i ∈ s, lam i ^ 2 * w i) / ∑ i ∈ s, lam i * w i := by
  rw [le_div_iff₀ hpos]
  exact mul_sum_le_sum_sq_mul s lam w g hlam hw hg

/-- Dropping the zero mode does not change `Σ λ w`. -/
theorem sum_filter_pos_mul_eq (s : Finset ι) (lam w : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) :
    ∑ i ∈ s.filter (fun i => 0 < lam i), lam i * w i = ∑ i ∈ s, lam i * w i := by
  rw [sum_filter_of_ne]
  intro i hi hne
  rcases (hlam i hi).eq_or_lt with h | h
  · exact absurd (by rw [← h]; simp) hne
  · exact h

/-- Dropping the zero mode does not change `Σ λ² w`. -/
theorem sum_filter_pos_sq_mul_eq (s : Finset ι) (lam w : ι → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) :
    ∑ i ∈ s.filter (fun i => 0 < lam i), lam i ^ 2 * w i = ∑ i ∈ s, lam i ^ 2 * w i := by
  rw [sum_filter_of_ne]
  intro i hi hne
  rcases (hlam i hi).eq_or_lt with h | h
  · exact absurd (by rw [← h]; simp) hne
  · exact h

/-- The manuscript's form with sums over positive eigenvalues only. -/
theorem le_div_filter_pos (s : Finset ι) (lam w : ι → ℝ) (g : ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, 0 < lam i → g ≤ lam i)
    (hpos : 0 < ∑ i ∈ s.filter (fun i => 0 < lam i), lam i * w i) :
    g ≤ (∑ i ∈ s.filter (fun i => 0 < lam i), lam i ^ 2 * w i) /
      ∑ i ∈ s.filter (fun i => 0 < lam i), lam i * w i := by
  rw [sum_filter_pos_mul_eq s lam w hlam] at hpos ⊢
  rw [sum_filter_pos_sq_mul_eq s lam w hlam]
  exact le_div_of_sum_pos s lam w g hlam hw hg hpos

/-- `Fintype` version of `mul_sum_le_sum_sq_mul`. -/
theorem mul_sum_le_sum_sq_mul_univ [Fintype ι] (lam w : ι → ℝ) (g : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 < lam i → g ≤ lam i) :
    g * ∑ i, lam i * w i ≤ ∑ i, lam i ^ 2 * w i :=
  mul_sum_le_sum_sq_mul univ lam w g (fun i _ => hlam i) (fun i _ => hw i) (fun i _ => hg i)

/-- `Fintype` version of `le_div_of_sum_pos`. -/
theorem le_div_of_sum_pos_univ [Fintype ι] (lam w : ι → ℝ) (g : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 < lam i → g ≤ lam i)
    (hpos : 0 < ∑ i, lam i * w i) :
    g ≤ (∑ i, lam i ^ 2 * w i) / ∑ i, lam i * w i :=
  le_div_of_sum_pos univ lam w g (fun i _ => hlam i) (fun i _ => hw i) (fun i _ => hg i) hpos

end RHM.Parts.PB3S1
