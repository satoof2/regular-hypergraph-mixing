import RHM.Parts.P11S3.Regular
import RHM.Observables
import RHM.Spectrum

/-! Public connectivity interface. The counted diameter and unscaled switch-energy
results are re-exported from P11S3.Regular; kernel connectivity is proved here
without depending on the downstream Pairs module. -/
namespace RHM.Connectivity
open Finset Spectrum P12S1
noncomputable section

 theorem diameter {n r d : ℕ} (hr : 0 < r) (x y : State n r d) :
    ∃ m, SwitchPath LegalStep x m y ∧
      m ≤ r * (r-1) * min x.val.card (n.choose r - x.val.card) :=
  regular_switch_diameter hr x y

 theorem transition (s : Parameters) (hs : Feasible s)
    (x : State s.n s.r s.d) (a : AcceptedSwitch x) :
    0 < paperKernel s x a.destination := by
  by_cases h : x = a.destination
  · rw [← h]
    exact lt_of_lt_of_le (by norm_num) (paperKernel_diagonal_ge_half s hs x)
  unfold paperKernel switchKernel
  rw [proposalKernel_offdiag _ _ h, acceptedProposalCount_eq_fiber_card]
  have ha := s.A_pos hs x
  have hf : Nonempty (AcceptedSwitch.Fiber x a.destination) := ⟨⟨a.key,a,rfl,rfl⟩⟩
  positivity

 theorem connected (s : Parameters) (hs : Feasible s) :
    Connected (paperKernel s) := by
  intro x y
  obtain ⟨m,p,bd⟩ := diameter (by have := hs.uniformity; omega) x y
  clear bd
  induction p with
  | nil => exact .refl
  | snoc _ step ih =>
    obtain ⟨a,rfl⟩ := step
    exact ih.tail (transition s hs _ a)

 theorem constant_of_zero_energy {n r d : ℕ} (hr : 0 < r)
    (f : State n r d → ℝ)
    (hz : (∑ h : State n r d, ∑ a : AcceptedSwitch h,
      (f h - f a.destination)^2) = 0) (x y : State n r d) : f x = f y :=
  constant_of_zero_switch_energy hr f hz x y

 theorem constant_of_zero_kernel_energy (s : Parameters) (hs : Feasible s)
    (f : State s.n s.r s.d → ℝ)
    (hz : (∑ x, ∑ y, paperKernel s x y * (f x - f y)^2) = 0)
    (x y : State s.n s.r s.d) : f x = f y := by
  apply constant_of_switch_invariant (by have := hs.uniformity; omega) f _ x y
  intro u a
  have hn := (paperKernel_isMarkov s hs).1
  have hu := (sum_eq_zero_iff_of_nonneg
    (fun u _ => sum_nonneg (fun v _ => mul_nonneg (hn u v) (sq_nonneg _)))).mp hz u (mem_univ _)
  have ha := (sum_eq_zero_iff_of_nonneg
    (fun v _ => mul_nonneg (hn u v) (sq_nonneg _))).mp hu a.destination (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left
    (ne_of_gt (transition s hs u a))))

end
end RHM.Connectivity
