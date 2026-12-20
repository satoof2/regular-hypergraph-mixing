import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# RHM-15-3: the exponential remainder for every `λδ`

Report 04, step 2, uses
`|1 - exp (-z) - z| ≤ z ^ 2 * exp |z| / 2` for every real `z`, applied to
`z = λ Δ` with `|Δ| ≤ δ`. `RHM.Drift.exp_remainder_small` and
`RHM.Drift.exp_step_error` need `|z| ≤ 1`; the statements here have no such
restriction and carry the factor `exp (λ δ) / 2` of report 04, inequality (★).
This module imports only Mathlib, so `RHM.Drift` or a later integration
module may import it.
-/

open Real

namespace RHM.Parts.P15S3

/-- For `t ≥ 0`, `exp (-t) - 1 + t ≤ t ^ 2 / 2`. -/
theorem exp_neg_sub_one_add_le (t : ℝ) (ht : 0 ≤ t) :
    exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun s => s ^ 2 / 2 - exp (-s) + 1 - s
  have hd : ∀ s, HasDerivAt h (s + exp (-s) - 1) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ => exp (-s)) (-exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h3 := ((h1.sub h2).add_const 1).sub (hasDerivAt_id s)
    convert h3 using 1
    simp
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun s _ => (hd s).continuousAt.continuousWithinAt)
    · exact (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    · intro s _
      rw [(hd s).deriv]
      linarith [add_one_le_exp (-s)]
  have := hmono (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  simp only [h] at this
  norm_num at this
  linarith

/-- For `t ≥ 0`, `exp t - 1 - t ≤ t ^ 2 * exp t / 2`. -/
theorem exp_sub_one_sub_le (t : ℝ) (ht : 0 ≤ t) :
    exp t - 1 - t ≤ t ^ 2 * exp t / 2 := by
  let g : ℝ → ℝ := fun s => s ^ 2 * exp s / 2 - exp s + 1 + s
  have hd : ∀ s, HasDerivAt g ((s ^ 2 / 2 + s - 1) * exp s + 1) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * exp s / 2)
        ((2 * s * exp s + s ^ 2 * exp s) / 2) s := by
      have := ((hasDerivAt_pow 2 s).mul (hasDerivAt_exp s)).div_const 2
      convert this using 1
      simp
    have h3 := ((h1.sub (hasDerivAt_exp s)).add_const 1).add (hasDerivAt_id s)
    convert h3 using 1
    simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun s _ => (hd s).continuousAt.continuousWithinAt)
    · exact (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    · intro s _
      rw [(hd s).deriv]
      -- `(1 - s) * exp s ≤ exp (-s) * exp s = 1`
      have h1 : (1 - s) * exp s ≤ 1 := by
        have := mul_le_mul_of_nonneg_right
          (by linarith [add_one_le_exp (-s)] : 1 - s ≤ exp (-s)) (exp_pos s).le
        rwa [← exp_add, neg_add_cancel, exp_zero] at this
      nlinarith [exp_pos s, sq_nonneg s]
  have := hmono (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  simp only [g] at this
  norm_num at this
  linarith

/-- The Taylor remainder with the factor `exp |z| / 2`, for every real `z`. -/
theorem exp_remainder_general (z : ℝ) :
    |1 - exp (-z) - z| ≤ z ^ 2 * exp |z| / 2 := by
  have hnn : 0 ≤ exp (-z) - 1 + z := by linarith [add_one_le_exp (-z)]
  have he : 1 - exp (-z) - z = -(exp (-z) - 1 + z) := by ring
  rw [he, abs_neg, abs_of_nonneg hnn]
  rcases le_total 0 z with hz | hz
  · have h := exp_neg_sub_one_add_le z hz
    have h1 : 1 ≤ exp |z| := one_le_exp (abs_nonneg z)
    nlinarith [sq_nonneg z]
  · have h := exp_sub_one_sub_le (-z) (by linarith)
    rw [abs_of_nonpos hz]
    simpa [neg_sq] using h

/-- Report 04, step 2: `|1 - exp (-λΔ) - λΔ| ≤ (λΔ) ^ 2 exp (λδ) / 2` when
`0 ≤ λ` and `|Δ| ≤ δ`. No bound on `λδ` is needed. -/
theorem exp_remainder_abs_bound (lam Δ δ : ℝ) (hlam : 0 ≤ lam) (hΔ : |Δ| ≤ δ) :
    |1 - exp (-(lam * Δ)) - lam * Δ| ≤ (lam * Δ) ^ 2 * exp (lam * δ) / 2 := by
  have h := exp_remainder_general (lam * Δ)
  have hle : exp |lam * Δ| ≤ exp (lam * δ) := by
    apply exp_le_exp.mpr
    rw [abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hΔ hlam
  have hsq := sq_nonneg (lam * Δ)
  nlinarith [mul_le_mul_of_nonneg_left hle hsq]

/-- One move of the exponential generator with the sharp factor:
`|(1 - exp (-λd)) / λ - d| ≤ λ exp (λδ) d ^ 2 / 2` for `λ > 0`, `|d| ≤ δ`. -/
theorem exp_step_error_sharp (lam d δ : ℝ) (hlam : 0 < lam) (hd : |d| ≤ δ) :
    |(1 - exp (-(lam * d))) / lam - d| ≤ lam * exp (lam * δ) * d ^ 2 / 2 := by
  have h := exp_remainder_abs_bound lam d δ hlam.le hd
  have he : (1 - exp (-(lam * d))) / lam - d =
      (1 - exp (-(lam * d)) - lam * d) / lam := by
    field_simp
  rw [he, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
  calc _ ≤ (lam * d) ^ 2 * exp (lam * δ) / 2 := h
    _ = _ := by ring

/-- Summed version over a finite family of outgoing proposals with
nonnegative rates. -/
theorem exp_step_error_sum_sharp {E : Type*} (s : Finset E) (c d : E → ℝ)
    (lam δ : ℝ) (hlam : 0 < lam)
    (hc : ∀ e ∈ s, 0 ≤ c e) (hd : ∀ e ∈ s, |d e| ≤ δ) :
    |∑ e ∈ s, c e * ((1 - exp (-(lam * d e))) / lam - d e)| ≤
      lam * exp (lam * δ) / 2 * ∑ e ∈ s, c e * (d e) ^ 2 := by
  calc
    _ ≤ ∑ e ∈ s, |c e * ((1 - exp (-(lam * d e))) / lam - d e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ s, lam * exp (lam * δ) / 2 * (c e * (d e) ^ 2) := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul, abs_of_nonneg (hc e he)]
      have h := exp_step_error_sharp lam (d e) δ hlam (hd e he)
      have := mul_le_mul_of_nonneg_left h (hc e he)
      calc _ ≤ c e * (lam * exp (lam * δ) * d e ^ 2 / 2) := this
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

end RHM.Parts.P15S3
