import RHM.Parts.P30S2
import RHM.Parts.P28S3
import Mathlib.Data.Nat.Choose.Bounds
namespace RHM.Parts.P30S3
open Spectrum Pairs P30S2
noncomputable section
variable (s : Parameters)

def G := s.A / s.N * gap (paperKernel s)

lemma density (hs : Feasible s) : s.p ∈ Set.Icc (0:ℝ) (1/2) := by
  have hn := (sizes s hs).1
  have l : 2*s.q ≤ s.D := by unfold Parameters.q; omega
  have b : (2:ℝ)*s.q ≤ s.D := by exact_mod_cast l
  have e : (s.D:ℝ) ≤ (s.n:ℝ)^(s.r-1) / (s.r-1).factorial := by
    refine (Nat.choose_le_pow_div (s.r-1) (s.n-1)).trans ?_
    gcongr
    exact Nat.sub_le _ _
  unfold Parameters.p
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
  linarith [(le_div_iff₀ (by positivity)).mp (b.trans e)]

lemma m_ge (hs : Feasible s) : 2 ≤ s.m := by
  obtain ⟨x,_,_⟩ := hs.two_states
  rw [s.m_eq_state_card x (by have := hs.uniformity; omega)]
  exact_mod_cast feasible_edge_count_ge_two s hs x

lemma scale (hs : Feasible s) : 2 ≤ s.A / s.N :=
  two_le_proposal_scale s hs (by exact_mod_cast N_pos s hs) (m_ge s hs)

def Good (ε : ℝ) (t : ℕ) := ∀ x, tv (kernelPow (paperKernel s) t x) uniform ≤ ε

def mixTime (ε : ℝ) := sInf {t : ℕ | Good s ε t}

lemma minimal (ε : ℝ) (t : ℕ) (h : Good s ε t) : mixTime s ε ≤ t :=
  Nat.sInf_le h

theorem attained (hs : Feasible s) {ε : ℝ} (he : 0 < ε) : Good s ε (mixTime s ε) := by
  obtain ⟨x,y,h⟩ := hs.two_states
  letI : Nontrivial (X s) := ⟨x,y,h⟩
  have hm := paperKernel_isMarkov s hs
  have hr := paperKernel_reversible s
  have hg := gap_pos hm hr (connected s hs)
  exact Nat.sInf_mem (s := {t : ℕ | Good s ε t})
    ⟨_,tv_le_at_log_ceiling hm hr (paperKernel_diagonal_ge_half s hs) hg he⟩

lemma floor_gap (hs : Feasible s) (h : (1-s.p)^3-1/16 ≤ G s) : 1/16 ≤ G s := by
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith [(density s hs).2] : 1/2 ≤ 1-s.p) 3
  linarith

def Mixing : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    (mixTime s ε : ℝ) ≤ 17 * (s.A / s.N) *
      (s.k * Real.log (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k) + Real.log (1/ε))

theorem mixing (hs : Feasible s) (h : (1-s.p)^3-1/16 ≤ G s) : Mixing s := by
  have aux (I : Fintype (State s.n s.r s.d)) :
      @IsMarkov _ I (paperKernel s) ∧
      1/16 ≤ s.A / s.N * @gap _ I (paperKernel s) ∧
      ∀ ε t, (∀ x, @tv _ I (@kernelPow _ I _ (paperKernel s) t x) (@uniform _ I) ≤ ε) →
        mixTime s ε ≤ t := by
    rw [Subsingleton.elim I (stateFintype s.n s.r s.d)]
    exact ⟨paperKernel_isMarkov s hs,floor_gap s hs h,minimal s⟩
  have e := mixing_le_of_gap_lower s hs (P := paperKernel s) (aux _).1
    (paperKernel_reversible s) (paperKernel_diagonal_ge_half s hs)
    (by norm_num : (0:ℝ) < 1/16) (aux _).2.1 (scale s hs) (mixTime s) (aux _).2.2
  rw [show (1:ℝ)/(1/16)+1 = 17 by norm_num] at e
  exact e

end
end RHM.Parts.P30S3
