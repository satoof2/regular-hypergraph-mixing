import RHM.Spectrum

/-! Independent import check for RHM-27: axiom audit and a non-vacuous instance. -/
open RHM RHM.Spectrum

#print axioms RHM.Spectrum.gap_eq_one_sub_lambdaTwo
#print axioms RHM.Spectrum.lambdaTwo_isGreatest
#print axioms RHM.Spectrum.gap_isLeast_eigen
#print axioms RHM.Spectrum.EigenData.gap_eq
#print axioms RHM.Spectrum.fixed_iff_const
#print axioms RHM.Spectrum.gap_pos
#print axioms RHM.Spectrum.second_moment_gap
#print axioms RHM.Spectrum.centered_family_residual
#print axioms RHM.Spectrum.gap_le_of_residual
#print axioms RHM.Spectrum.tv_le

/-- The two-state kernel with all entries `1/2`. -/
noncomputable def halfKernel : Kernel (Fin 2) := fun _ _ => 1 / 2

theorem halfKernel_markov : IsMarkov halfKernel :=
  ⟨fun _ _ => by norm_num [halfKernel], fun _ => by simp [halfKernel]⟩

theorem halfKernel_symm : IsReversibleUniform halfKernel := fun _ _ => rfl

theorem halfKernel_lazy : ∀ x, 1 / 2 ≤ halfKernel x x := fun _ => le_refl _

theorem halfKernel_connected : Connected halfKernel := fun x y =>
  Relation.ReflTransGen.single (by norm_num [halfKernel])

example : 0 < gap halfKernel :=
  gap_pos halfKernel_markov halfKernel_symm halfKernel_connected

example (x : Fin 2) (t : ℕ) :
    tv (kernelPow halfKernel t x) uniform ≤
      Real.sqrt 2 * Real.exp (-(t * gap halfKernel)) / 2 := by
  simpa using tv_le halfKernel_markov halfKernel_symm halfKernel_lazy x t
