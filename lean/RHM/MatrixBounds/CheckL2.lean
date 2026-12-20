import RHM.MatrixBounds.L2
open RHM.MatrixBounds
open scoped Matrix.L2OpNorm
example {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : IsSymm U) :
    ‖U‖ ≤ √(√(traceFour U)) :=
  (normBound_iff U (Real.sqrt_nonneg _)).1 (normBound_traceFour U hU)
#print axioms euclid_norm_eq
#print axioms apply_eq_mulVec
#print axioms l2_opNorm_le_of_normBound
#print axioms normBound_l2_opNorm
#print axioms normBound_iff
