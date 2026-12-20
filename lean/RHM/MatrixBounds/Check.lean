import RHM.MatrixBounds

/-! Independent import check for RHM-22. Not part of the default build. -/
open RHM.MatrixBounds

-- Usage example: symmetric fourth-trace bound, then polarized bilinear error.
example {ι : Type} [Fintype ι] (U : Matrix ι ι ℝ) (hU : IsSymm U) (u v : ι → ℝ) :
    |bilin U u v| ≤ √(√(traceFour U)) * (csq u + csq v) / 2 :=
  (normBound_traceFour U hU).bilin_le_half (Real.sqrt_nonneg _) u v

-- Usage example: non-symmetric exceptional matrix on seats with support counts.
example {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) (a b : ℝ)
    (hM : ∀ i j, |M i j| ≤ 1)
    (ha : ∀ i, ((Finset.univ.filter fun j => M i j ≠ 0).card : ℝ) ≤ a)
    (hb : ∀ j, ((Finset.univ.filter fun i => M i j ≠ 0).card : ℝ) ≤ b) :
    NormBound M (√(a * b)) := by
  simpa using schur_count M zero_le_one hM ha hb

#print axioms inner_eq_cdot_div
#print axioms abs_cdot_le
#print axioms weighted_cs
#print axioms schur_sq
#print axioms schur
#print axioms symm_rowAbsSum
#print axioms schur_count
#print axioms NormBound.mono
#print axioms NormBound.bilin_le_half
#print axioms NormBound.quad_le
#print axioms NormBound.add
#print axioms bilin_sq_le_frobenius
#print axioms traceFour_eq_gram_sq
#print axioms traceFour_nonneg
#print axioms traceFour_eq_trace
#print axioms csq_apply_le
#print axioms normBound_traceFour
#print axioms normBound_of_traceFour_le
#print axioms weighted_sqrt_le
#print axioms weighted_fourth_root_le
