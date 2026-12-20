import RHM.MatrixBounds
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! `NormBound` is exactly an upper bound for Mathlib's ℓ² operator norm
`Matrix.l2_opNorm` (scoped instance `Matrix.L2OpNorm`). -/
namespace RHM.MatrixBounds

open Finset Matrix
open scoped Matrix.L2OpNorm

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem euclid_norm_eq {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    ‖x‖ = √(csq (fun i => x i)) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [csq, cdot, Real.norm_eq_abs, sq_abs]
  exact sum_congr rfl fun i _ => sq (x i)

omit [Fintype ι] [DecidableEq κ] in
theorem apply_eq_mulVec (M : Matrix ι κ ℝ) (v : κ → ℝ) : apply M v = M *ᵥ v := by
  funext i; simp [apply, Matrix.mulVec, dotProduct]

/-- A `NormBound` bounds Mathlib's ℓ² operator norm. -/
theorem l2_opNorm_le_of_normBound (M : Matrix ι κ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : NormBound M K) : ‖M‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  set v : κ → ℝ := fun j => x j
  set y : ι → ℝ := apply M v
  have hy : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x : ι → ℝ) = y := by
    funext i
    show (M *ᵥ v) i = y i
    rw [← apply_eq_mulVec]
  have hxy : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ =
      √(csq y) := by
    rw [euclid_norm_eq]; exact congrArg (fun f => √(csq f)) hy
  rw [hxy, euclid_norm_eq]
  have hb := h y v
  rw [bilin_eq_cdot_apply] at hb
  change |csq y| ≤ K * √(csq y) * √(csq v) at hb
  rw [abs_of_nonneg (csq_nonneg y)] at hb
  have hss : √(csq y) * √(csq y) ≤ (K * √(csq v)) * √(csq y) := by
    calc √(csq y) * √(csq y) = csq y := Real.mul_self_sqrt (csq_nonneg y)
      _ ≤ K * √(csq y) * √(csq v) := hb
      _ = (K * √(csq v)) * √(csq y) := by ring
  rcases (Real.sqrt_nonneg (csq y)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hK (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right hss hpos

/-- Conversely, Mathlib's ℓ² operator norm is a `NormBound`. -/
theorem normBound_l2_opNorm (M : Matrix ι κ ℝ) : NormBound M ‖M‖ := by
  intro u v
  rw [bilin_eq_cdot_apply]
  refine (abs_cdot_le u (apply M v)).trans ?_
  have h := Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv κ ℝ).symm v)
  have e1 : ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ (EuclideanSpace.equiv κ ℝ).symm v)‖ =
      √(csq (apply M v)) := by
    rw [euclid_norm_eq, apply_eq_mulVec]; rfl
  have e2 : ‖(EuclideanSpace.equiv κ ℝ).symm v‖ = √(csq v) := by
    rw [euclid_norm_eq]; rfl
  rw [e1, e2] at h
  calc √(csq u) * √(csq (apply M v)) ≤ √(csq u) * (‖M‖ * √(csq v)) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = ‖M‖ * √(csq u) * √(csq v) := by ring

/-- `NormBound M K ↔ ‖M‖ ≤ K` for `K ≥ 0`. -/
theorem normBound_iff (M : Matrix ι κ ℝ) {K : ℝ} (hK : 0 ≤ K) :
    NormBound M K ↔ ‖M‖ ≤ K :=
  ⟨l2_opNorm_le_of_normBound M hK, fun h => (normBound_l2_opNorm M).mono h⟩

end
end RHM.MatrixBounds
