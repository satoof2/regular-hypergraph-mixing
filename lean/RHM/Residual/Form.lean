import RHM.Parts.P28S3
import Mathlib.Data.Nat.Choose.Bounds
namespace RHM.Residual
open Finset Pairs Codegree P17S1
noncomputable section
variable (s : Parameters)
lemma one (hs : Feasible s) (x : X s) (p : Pair s.n) :
    Q (fun _ _ => 1) (entry s x) p / s.n =
    2*((s.n:ℝ)-1)/s.n * psi s p x := by
  have hn := (sizes s hs).1
  have col (i j : Fin s.n) : column (fun _ _ => 1) (entry s x) i j =
      ((s.n:ℝ)-1)*entry s x i j := by
    have e : ∑ k ∈ univ.erase j, entry s x k j = 0 := by
      have t := row_zero s hn x j
      rw [← add_sum_erase _ _ (mem_univ j),show entry s x j j = 0 by simp [entry],zero_add] at t
      exact (sum_congr rfl fun k _ => Pairs.symm s x k j).trans t
    simp only [column,one_mul,sum_sub_distrib,e,sub_zero,sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ s.n),Nat.cast_one]
  rw [Q,col,col,Pairs.symm s x p.val.2 p.val.1,psi]
  ring

def dev (x : X s) (i j : Fin s.n) := if i = j then (0:ℝ) else w s x i j - (1-s.p)
def xi (x : X s) := ⨆ i, ⨆ j, |dev s x i j|

lemma bounds (hs : Feasible s) (x : X s) :
    0 ≤ 1-s.p ∧ 1-s.p ≤ 1 ∧ 0 ≤ xi s x ∧ xi s x ≤ 1 := by
  obtain ⟨hn,hq⟩ := sizes s hs
  letI : Nonempty (Fin s.n) := ⟨⟨0,by omega⟩⟩
  have hp : s.p ≤ 1 := by
    rw [Parameters.p,div_le_iff₀ (by positivity),one_mul,mul_comm]
    apply (le_div_iff₀ (by positivity)).mp
    refine (Nat.cast_le.mpr (min_le_right _ _ |>.trans (Nat.sub_le _ _)) : (s.q:ℝ) ≤ s.D).trans ?_
    refine (Nat.choose_le_pow_div (s.r-1) (s.n-1)).trans ?_
    gcongr
    exact Nat.sub_le _ _
  have h0 : 0 ≤ s.p := by unfold Parameters.p; positivity
  refine ⟨by linarith,by linarith,?_,?_⟩
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary _) (le_ciSup_of_le
      (Set.finite_range _).bddAbove (Classical.arbitrary _) (abs_nonneg _))
  unfold xi
  refine ciSup_le fun i => ciSup_le fun j => ?_
  have hw : w s x i j ≤ 1 := by
    rw [w,div_le_iff₀ (by positivity),one_mul]
    exact Nat.cast_le.mpr (state_hLink_le x i j)
  have hl : 0 ≤ w s x i j := by unfold w; positivity
  unfold dev
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma dev_le (x : X s) (i j) : |dev s x i j| ≤ xi s x :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i (le_ciSup (Set.finite_range (fun k => |dev s x i k|)).bddAbove j)

lemma dsymm (x : X s) (i j) : dev s x i j = dev s x j i := by
  by_cases h : i = j
  · rw [h]
  simp [dev,h,Ne.symm h,w,state_hLink_symm x h]

lemma forms (hs : Feasible s) (x : X s) (u : Fin s.n → Fin s.n → ℝ)
    (hd : ∀ i, u i i = 0) (he : ∀ i j, u i j = u j i) :
    |(∑ p : Pair s.n, u p.val.1 p.val.2 * Q (dev s x) u p) / s.n| ≤
      2*xi s x * ∑ p : Pair s.n, u p.val.1 p.val.2 ^ 2 := by
  have hn := (sizes s hs).1
  have t := form u (dev s x) hd he _ (bounds s hs x).2.2.1 (dsymm s x)
    (fun i j => (abs_le.mp (dev_le s x i j)).2)
  have v := form u (fun i j => -dev s x i j) hd he _ (bounds s hs x).2.2.1
    (by intros i j; simp only [dsymm s x i j]) (fun i j => neg_le.mp (abs_le.mp (dev_le s x i j)).1)
  have e (p) : Q (fun i j => -dev s x i j) u p = -Q (dev s x) u p := by
    simp only [Q,column,neg_mul,sum_neg_distrib]; ring
  simp only [e,mul_neg,sum_neg_distrib] at v
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg s.n : (0:ℝ) ≤ s.n),div_le_iff₀ (by positivity)]
  exact (abs_le.mpr ⟨neg_le.mp v,t⟩).trans_eq (by ring)

end
end RHM.Residual
