import RHM.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quadratic-form identities for a finite symmetric Markov kernel.
Dot products are counting sums; the uniform inner product of `RHM.inner` is the same
sum divided by `Fintype.card Ω`. -/
namespace RHM.Spectrum
open Matrix Finset

noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem applyKernel_eq_mulVec (P : Kernel Ω) (f : Ω → ℝ) :
    applyKernel P f = Matrix.of P *ᵥ f := rfl

theorem applyKernel_add (P : Kernel Ω) (f g : Ω → ℝ) :
    applyKernel P (f + g) = applyKernel P f + applyKernel P g := by
  simp [applyKernel_eq_mulVec, mulVec_add]

theorem applyKernel_sub (P : Kernel Ω) (f g : Ω → ℝ) :
    applyKernel P (f - g) = applyKernel P f - applyKernel P g := by
  simp [applyKernel_eq_mulVec, mulVec_sub]

theorem applyKernel_smul (P : Kernel Ω) (c : ℝ) (f : Ω → ℝ) :
    applyKernel P (c • f) = c • applyKernel P f := by
  simp [applyKernel_eq_mulVec, mulVec_smul]

theorem mean_eq_dot (f : Ω → ℝ) :
    mean f = ((fun _ => (1 : ℝ)) ⬝ᵥ f) / Fintype.card Ω := by
  simp [mean, dotProduct]

theorem inner_eq_dot (f g : Ω → ℝ) : inner f g = (f ⬝ᵥ g) / Fintype.card Ω := by
  simp [inner, mean, dotProduct]

theorem mean_eq_zero_iff [Nonempty Ω] (f : Ω → ℝ) :
    mean f = 0 ↔ (fun _ => (1 : ℝ)) ⬝ᵥ f = 0 := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean_eq_dot, div_eq_zero_iff]
  tauto

/-- Symmetry moves the kernel across the counting dot product. -/
theorem dot_applyKernel (P : Kernel Ω) (hS : IsReversibleUniform P) (f g : Ω → ℝ) :
    f ⬝ᵥ applyKernel P g = applyKernel P f ⬝ᵥ g := by
  simp only [dotProduct, applyKernel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hS y x]; ring

theorem col_sum (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P) (y : Ω) :
    ∑ x, P x y = 1 := by
  simpa [hS _ y] using hM.row_sum y

theorem applyKernel_const (P : Kernel Ω) (hM : IsMarkov P) (c : ℝ) :
    applyKernel P (fun _ => c) = fun _ => c := by
  funext x
  simp [applyKernel, ← Finset.sum_mul, hM.row_sum x]

/-- Constants are preserved, so the mean is preserved. -/
theorem ones_dot_applyKernel (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ applyKernel P f = (fun _ => (1 : ℝ)) ⬝ᵥ f := by
  rw [dot_applyKernel P hS, applyKernel_const P hM]

private theorem weighted_sq_sum (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * f x ^ 2 = f ⬝ᵥ f ∧
      ∑ x, ∑ y, P x y * f y ^ 2 = f ⬝ᵥ f := by
  constructor
  · simp only [← Finset.sum_mul, dotProduct, hM.row_sum, one_mul, sq]
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, dotProduct, col_sum P hM hS, one_mul, sq]

theorem dot_applyKernel_eq_sum (P : Kernel Ω) (f : Ω → ℝ) :
    f ⬝ᵥ applyKernel P f = ∑ x, ∑ y, P x y * (f x * f y) := by
  simp only [dotProduct, applyKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Dirichlet form identity. -/
theorem sum_sq_sub (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * (f x - f y) ^ 2 =
      2 * (f ⬝ᵥ f - f ⬝ᵥ applyKernel P f) := by
  obtain ⟨h1, h2⟩ := weighted_sq_sum P hM hS f
  have : ∀ x y, P x y * (f x - f y) ^ 2 =
      P x y * f x ^ 2 + P x y * f y ^ 2 - 2 * (P x y * (f x * f y)) := fun x y => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2,
    dot_applyKernel_eq_sum]
  ring

theorem sum_sq_add (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * (f x + f y) ^ 2 =
      2 * (f ⬝ᵥ f + f ⬝ᵥ applyKernel P f) := by
  obtain ⟨h1, h2⟩ := weighted_sq_sum P hM hS f
  have : ∀ x y, P x y * (f x + f y) ^ 2 =
      P x y * f x ^ 2 + P x y * f y ^ 2 + 2 * (P x y * (f x * f y)) := fun x y => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, dot_applyKernel_eq_sum]
  ring

theorem dot_applyKernel_le (P : Kernel Ω) (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : f ⬝ᵥ applyKernel P f ≤ f ⬝ᵥ f := by
  have h := sum_sq_sub P hM hS f
  have : 0 ≤ ∑ x, ∑ y, P x y * (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hM.nonneg x y) (sq_nonneg _)
  linarith

/-- A lazy symmetric Markov kernel is positive semidefinite. -/
theorem dot_applyKernel_nonneg_of_lazy [DecidableEq Ω] (P : Kernel Ω) (hM : IsMarkov P)
    (hS : IsReversibleUniform P) (hL : ∀ x, 1 / 2 ≤ P x x) (f : Ω → ℝ) :
    0 ≤ f ⬝ᵥ applyKernel P f := by
  set K : Kernel Ω := fun x y => 2 * P x y - if x = y then 1 else 0
  have hKn : ∀ x y, 0 ≤ K x y := by
    intro x y
    by_cases h : x = y
    · subst h; simp [K]; linarith [hL x]
    · simp [K, h]; linarith [hM.nonneg x y]
  have hKM : IsMarkov K := ⟨hKn, fun x => by
    simp [K, Finset.sum_sub_distrib, ← Finset.mul_sum, hM.row_sum x]; norm_num⟩
  have hKS : IsReversibleUniform K := fun x y => by
    simp only [K, hS x y]; by_cases h : x = y <;> simp [h, eq_comm]
  have hKf : applyKernel K f = (2 : ℝ) • applyKernel P f - f := by
    funext x
    simp only [K, applyKernel, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := sum_sq_add K hKM hKS f
  have hnn : 0 ≤ ∑ x, ∑ y, K x y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hKn x y) (sq_nonneg _)
  rw [hKf, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

end
end RHM.Spectrum
