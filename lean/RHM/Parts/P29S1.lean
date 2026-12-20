import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# RHM-29-1: a point of small residual under a weighted mean-square bound

main.tex (7f61b43) L417-421. Expand the pair family `ψ` in an orthonormal eigenbasis of
`A(I-P)/N`: the eigenvalue `λ_i` gets weight `w_i = Σ_b ⟨e_i, ψ_b⟩² ≥ 0`, and the total
weight is `H₀ > 0`. The residual ratio equals the weighted mean
`Σ w_i (λ_i - c)² / Σ w_i` with `c = 2(1-p)`. If this mean is below `α²`, some index of
positive weight has `|λ_i - c| < α` ("if all eigenvalues were at distance at least `α`
from `2(1-p)`, the numerator would be at least `α² H₀`").

Main declarations, over a `Finset` and for `Fintype` indices:
* `exists_pos_weight_abs_sub_lt` : `Σ w (λ-c)² < α² Σ w` ⇒ `∃ i ∈ s, 0 < w i ∧ |λ i - c| < α`.
* `exists_pos_weight_abs_sub_lt_of_mean` : the same with the mean `Σ w (λ-c)² / Σ w < α²`.
* `exists_pos_weight_abs_sub_le` : the non-strict version (`≤ α²` gives `≤ α`, `0 ≤ α`).
-/

namespace RHM.Parts.P29S1

open Finset

variable {ι : Type*}

/-- If every positive-weight point is at distance at least `α ≥ 0`, the weighted square sum
is at least `α² Σ w`. -/
theorem sq_mul_sum_le_of_forall (s : Finset ι) (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hα : 0 ≤ α)
    (hfar : ∀ i ∈ s, 0 < w i → α ≤ |lam i - c|) :
    α ^ 2 * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * (lam i - c) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (hw i hi).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have h1 : α ^ 2 ≤ (lam i - c) ^ 2 := by
      rw [← sq_abs (lam i - c)]
      exact pow_le_pow_left₀ hα (hfar i hi hpos) 2
    nlinarith

/-- Main finite lemma (strict form). Positivity of `Σ w` is implied by the strict
hypothesis and is not assumed. -/
theorem exists_pos_weight_abs_sub_lt (s : Finset ι) (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hα : 0 < α)
    (hres : ∑ i ∈ s, w i * (lam i - c) ^ 2 < α ^ 2 * ∑ i ∈ s, w i) :
    ∃ i ∈ s, 0 < w i ∧ |lam i - c| < α := by
  by_contra h
  push_neg at h
  have := sq_mul_sum_le_of_forall s w lam c α hw hα.le h
  linarith

/-- Strict form with the weighted mean, as the residual ratio is written in the paper. -/
theorem exists_pos_weight_abs_sub_lt_of_mean (s : Finset ι) (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hα : 0 < α)
    (hres : (∑ i ∈ s, w i * (lam i - c) ^ 2) / ∑ i ∈ s, w i < α ^ 2) :
    ∃ i ∈ s, 0 < w i ∧ |lam i - c| < α := by
  refine exists_pos_weight_abs_sub_lt s w lam c α hw hα ?_
  rwa [div_lt_iff₀ hW] at hres

/-- Non-strict form: `Σ w (λ-c)² ≤ α² Σ w` with `Σ w > 0` gives a positive-weight point at
distance at most `α`. -/
theorem exists_pos_weight_abs_sub_le (s : Finset ι) (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i) (hα : 0 ≤ α)
    (hres : ∑ i ∈ s, w i * (lam i - c) ^ 2 ≤ α ^ 2 * ∑ i ∈ s, w i) :
    ∃ i ∈ s, 0 < w i ∧ |lam i - c| ≤ α := by
  by_contra h
  push_neg at h
  -- every positive-weight point satisfies `α < |λ i - c|`; pick one to get strictness
  obtain ⟨j, hj, hwj⟩ : ∃ j ∈ s, 0 < w j := by
    by_contra h'
    push_neg at h'
    have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos h'
    linarith
  have hlt : ∀ i ∈ s, w i * α ^ 2 ≤ w i * (lam i - c) ^ 2 := by
    intro i hi
    rcases (hw i hi).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have : α ^ 2 ≤ (lam i - c) ^ 2 := by
        rw [← sq_abs (lam i - c)]
        exact pow_le_pow_left₀ hα (h i hi hpos).le 2
      nlinarith
  have hjlt : w j * α ^ 2 < w j * (lam j - c) ^ 2 := by
    have : α ^ 2 < (lam j - c) ^ 2 := by
      rw [← sq_abs (lam j - c)]
      exact pow_lt_pow_left₀ (h j hj hwj) hα two_ne_zero
    exact mul_lt_mul_of_pos_left this hwj
  have := Finset.sum_lt_sum hlt ⟨j, hj, hjlt⟩
  rw [← Finset.sum_mul] at this
  linarith

section Fintype

variable [Fintype ι]

/-- `Fintype` version of `exists_pos_weight_abs_sub_lt`. -/
theorem exists_pos_weight_abs_sub_lt_univ (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hα : 0 < α)
    (hres : ∑ i, w i * (lam i - c) ^ 2 < α ^ 2 * ∑ i, w i) :
    ∃ i, 0 < w i ∧ |lam i - c| < α := by
  obtain ⟨i, -, h⟩ :=
    exists_pos_weight_abs_sub_lt Finset.univ w lam c α (fun i _ => hw i) hα hres
  exact ⟨i, h⟩

/-- `Fintype` version of `exists_pos_weight_abs_sub_lt_of_mean`. -/
theorem exists_pos_weight_abs_sub_lt_of_mean_univ (w lam : ι → ℝ) (c α : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) (hα : 0 < α)
    (hres : (∑ i, w i * (lam i - c) ^ 2) / ∑ i, w i < α ^ 2) :
    ∃ i, 0 < w i ∧ |lam i - c| < α := by
  obtain ⟨i, -, h⟩ :=
    exists_pos_weight_abs_sub_lt_of_mean Finset.univ w lam c α (fun i _ => hw i) hW hα hres
  exact ⟨i, h⟩

end Fintype

end RHM.Parts.P29S1
