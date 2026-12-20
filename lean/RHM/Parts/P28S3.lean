import RHM.Parts.P28S2
import RHM.Observables
import RHM.Spectrum

namespace RHM.Pairs
open Finset Spectrum P12S1
noncomputable section
variable (s : Parameters)

theorem transition (hs : Feasible s) (x : X s) (a : AcceptedSwitch x) :
    0 < paperKernel s x a.destination := by
  by_cases h : x = a.destination
  · rw [← h]
    exact lt_of_lt_of_le (by norm_num) (paperKernel_diagonal_ge_half s hs x)
  unfold paperKernel switchKernel
  rw [proposalKernel_offdiag _ _ h,acceptedProposalCount_eq_fiber_card]
  have ha := s.A_pos hs x
  have hf : Nonempty (AcceptedSwitch.Fiber x a.destination) := ⟨⟨a.key,a,rfl,rfl⟩⟩
  positivity

theorem connected (hs : Feasible s) : Connected (paperKernel s) := by
  intro x y
  obtain ⟨m,p,bd⟩ := regular_switch_diameter (by have := hs.uniformity; omega) x y
  clear bd
  induction p with
  | nil => exact .refl
  | snoc _ step ih =>
    obtain ⟨a,rfl⟩ := step
    exact ih.tail (transition s hs _ a)

lemma rayleigh (hs : Feasible s) (g : X s → ℝ) (hg : mean g = 0) :
    s.A * gap (paperKernel s) * inner g g ≤ inner g (laplacian s.A (paperKernel s) g) := by
  obtain ⟨x,_,_⟩ := hs.two_states
  letI : Nonempty (X s) := ⟨x⟩
  by_cases h : g = 0
  · simp [h,inner,mean]
  have low := csInf_le (gapSet_bddBelow (paperKernel_isMarkov s hs) (paperKernel_reversible s))
    (rayleigh_mem_gapSet (paperKernel s) hg h)
  rw [← gap_eq_sInf] at low
  have hp := dot_self_pos h
  have l := mul_le_mul_of_nonneg_right low hp.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at l
  have e : inner g (laplacian s.A (paperKernel s) g) =
      s.A * inner g (laplacian 1 (paperKernel s) g) := by
    simp only [inner,mean,laplacian,one_mul,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [e,inner_laplacian_one,inner_eq_dot,mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l (by positivity)) (s.A_pos hs x).le

def total := ∑ p, inner (psi s p) (laplacian s.A (paperKernel s) (psi s p))

lemma aggregate (g : Pair s.n → X s → ℝ) :
    (∑ p, inner (psi s p) (g p)) = mean (fun x => ∑ p, psi s p x * g p x) := by
  unfold inner mean
  rw [← sum_div,sum_comm]

lemma mass_eq : H₀ s = mean (fun x => ∑ p, psi s p x ^ 2) := by
  rw [H₀,aggregate]
  simp only [sq]

theorem energy_le (hs : Feasible s) : total s ≤ 2 * (s.N:ℝ) * H₀ s := by
  rw [total,aggregate,mass_eq,mean,mean,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => pointwise s hs x) (by positivity)

lemma N_pos (hs : Feasible s) : 0 < (s.N:ℝ) := by
  obtain ⟨hn,hq⟩ := sizes s hs
  exact_mod_cast Nat.mul_pos (by omega : 0 < s.n) hq

theorem gap_upper (hs : Feasible s) : s.A / s.N * gap (paperKernel s) ≤ 2 := by
  have l : s.A * gap (paperKernel s) * H₀ s ≤ total s := by
    rw [H₀,mul_sum]
    exact sum_le_sum fun p _ => rayleigh s hs _ (centered s hs p)
  rw [div_mul_eq_mul_div,div_le_iff₀ (N_pos s hs)]
  exact le_of_mul_le_mul_right (l.trans (energy_le s hs)) (mass_pos s hs)

theorem sparse_upper (hs : Feasible s) :
    s.A / s.N * gap (paperKernel s) ≤ 2 * (1-s.p) + 2*s.p := by
  rw [show 2 * (1-s.p) + 2*s.p = 2 by ring]
  exact gap_upper s hs

variable {k : ℕ}
def seatPsi (z : SimpleArr s.n s.d k s.r) (p : Pair s.n) :=
  psi s p (family z.val z.property)

theorem weights (hs : Feasible s) (hk : k * s.r = s.n * s.d) :
    0 < Observables.mass (seatPsi s (k := k)) ∧
      Observables.psiEnergy s.N (seatPsi s (k := k)) ≤ 2 := by
  obtain ⟨x,_,_⟩ := hs.two_states
  have hr : 0 < s.r := by have := hs.uniformity; omega
  have hm : Observables.mass (seatPsi s (k := k)) = H₀ s := by
    rw [mass_eq]
    exact mean_family hr hk (fun y => ∑ p, psi s p y ^ 2)
  have hn := N_pos s hs
  have hp := mass_pos s hs
  refine ⟨hm.symm ▸ hp,?_⟩
  rw [Observables.psiEnergy,Observables.energy,hm,div_le_iff₀ (mul_pos hn hp),← mul_assoc]
  refine le_trans (le_of_eq ?_) (energy_le s hs)
  rw [total,aggregate]
  change mean (fun z : SimpleArr s.n s.d k s.r =>
    ∑ p, seatPsi s z p * Seats.L (psi s p) z) = _
  simp_rw [Seats.L_eq_laplacian s (s.A_pos hs x)]
  exact mean_family hr hk (fun y => ∑ p, psi s p y * laplacian s.A (paperKernel s) (psi s p) y)

/-- Only the observables need a change of degree. The gap bound kept s.A. -/
def reduced : Parameters := ⟨s.n,s.r,s.q⟩

theorem reduced_feasible (hs : Feasible s) : Feasible (reduced s) := by
  refine ⟨hs.uniformity,(min_le_left _ _).trans hs.degree_bound,?_⟩
  change ∃ x y : State s.n s.r s.q, x ≠ y
  rcases min_choice s.d (s.D-s.d) with h|h
  · rw [Parameters.q,h]
    exact hs.two_states
  · rw [Parameters.q,h]
    obtain ⟨x,y,ne⟩ := hs.two_states
    let E := complementEquiv (by have := hs.uniformity; omega : 0 < s.r) hs.degree_bound
    exact ⟨E x,E y,fun eq => ne (E.injective eq)⟩

theorem reduced_N : (reduced s).N = s.N := by
  change s.n * min s.q (s.D - s.q) = s.n * s.q
  rw [min_eq_left (by unfold Parameters.q; omega : s.q ≤ s.D - s.q)]

theorem reduced_weights (hs : Feasible s) :
    let v := seatPsi (reduced s) (k := s.N / s.r)
    0 < Observables.mass v ∧ Observables.psiEnergy s.N v ≤ 2 := by
  have hf := reduced_feasible s hs
  obtain ⟨x,_,_⟩ := hf.two_states
  have hk : s.N / s.r * s.r = s.n * s.q := by
    have e := state_edge_count x (by have := hf.uniformity; omega)
    change x.val.card = s.N / s.r at e
    rw [← e]
    exact state_edge_count_mul x
  have h := weights (reduced s) hf hk
  rw [reduced_N] at h
  exact h

end
end RHM.Pairs
