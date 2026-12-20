import RHM.Codegree
import RHM.Parts.P11S3.Regular

namespace RHM.Pairs
open Finset Codegree P17S1 P17S2
noncomputable section
variable {n r d : ℕ}

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev X (s : Parameters) := State s.n s.r s.d

def center (s : Parameters) : ℝ := ((s.r-1 : ℕ) : ℝ) * s.d / (s.n-1 : ℕ)
def entry (s : Parameters) (x : X s) (i j : Fin s.n) : ℝ :=
  if i = j then 0 else Y {i,j} x - center s
def psi (s : Parameters) (p : Pair s.n) (x : X s) := entry s x p.val.1 p.val.2

lemma symm (s : Parameters) (x : X s) (i j : Fin s.n) :
    entry s x i j = entry s x j i := by
  simp only [entry, eq_comm (a := i) (b := j), pair_comm i j]

lemma sizes (s : Parameters) (hs : Feasible s) : 2 ≤ s.n ∧ 0 < s.q := by
  obtain ⟨x,y,h⟩ := hs.two_states
  have hr := hs.uniformity
  have ha : ∃ z : X s, Nonempty (AcceptedSwitch z) := by
    by_contra! hh
    exact h (constant_of_switch_invariant (by omega) id (fun z a => False.elim (hh z ⟨a⟩)) x y)
  obtain ⟨z,⟨a⟩⟩ := ha
  have hn := a.proposal.vertices_ne
  have hq : 0 < hLink (edgeSets z) s.r a.proposal.u a.proposal.v :=
    card_pos.mpr ⟨_,exclusive a⟩
  exact ⟨by have := a.proposal.u.isLt; have := a.proposal.v.isLt; omega,
    hq.trans_le (state_hLink_le z _ _)⟩

lemma row_zero (s : Parameters) (hn : 2 ≤ s.n) (x : X s) (i : Fin s.n) :
    ∑ j, entry s x i j = 0 := by
  have e := state_sum_edgeCount_insert x {i}
  have b : edgeCount (edgeSets x) {i} = s.d := by
    simpa [edgeCount] using edgeSets_degree x i
  rw [b,card_singleton,sdiff_singleton_eq_erase] at e
  rw [← add_sum_erase _ _ (mem_univ i),show entry s x i i = 0 by simp [entry],zero_add]
  trans ∑ j ∈ univ.erase i, (Y {j,i} x - center s)
  · exact sum_congr rfl fun j hj => by
      rw [entry,if_neg (ne_of_mem_erase hj).symm,pair_comm]
  rw [sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,center,mul_div_cancel₀ _ (by exact_mod_cast (show s.n-1 ≠ 0 by omega) : ((s.n-1:ℕ):ℝ) ≠ 0)]
  unfold Y
  rw [← Nat.cast_sum,e,Nat.cast_mul,sub_self]

private def turn (σ : Equiv.Perm (Fin n)) : Edge n r ↪ Edge n r where
  toFun e := ⟨e.val.map σ.toEmbedding, by simp [e.property]⟩
  inj' := by
    intro a b h
    exact Subtype.ext (map_injective _ (congrArg Subtype.val h))

private def move (σ : Equiv.Perm (Fin n)) (x : State n r d) : State n r d :=
  ⟨x.val.map (turn σ), by
    intro v
    rw [filter_map,card_map]
    refine Eq.trans ?_ (x.property (σ.symm v))
    congr 1
    ext e
    simp [turn,Function.comp_def,Equiv.eq_symm_apply]⟩

private lemma move_inv (σ : Equiv.Perm (Fin n)) (x : State n r d) :
    move σ.symm (move σ x) = x := by
  apply Subtype.ext
  change (x.val.map (turn σ)).map (turn σ.symm) = _
  rw [map_map]
  have e : (turn (r := r) σ).trans (turn σ.symm) = Function.Embedding.refl _ := by
    ext a v
    simp [turn]
  rw [e,map_refl]

lemma sum_swap (i j k : Fin n) (h : i ≠ j) (g : i ≠ k) :
    ∑ x : State n r d, Y {i,j} x = ∑ x : State n r d, Y {i,k} x := by
  let σ := Equiv.swap j k
  let E : Equiv.Perm (State n r d) := ⟨move σ,move σ.symm,move_inv σ,move_inv σ.symm⟩
  rw [← Equiv.sum_comp E (Y {i,k})]
  refine sum_congr rfl fun x _ => ?_
  change Y {i,j} x = Y {i,k} (move σ x)
  unfold Y edgeCount edgeSets move
  rw [filter_map,filter_map,filter_map,card_map,card_map,card_map]
  congr 2
  ext e
  simp [insert_subset_iff,Function.comp_def,turn,σ,Equiv.swap_apply_of_ne_of_ne h g,
    ← Equiv.symm_apply_eq]

theorem centered (s : Parameters) (hs : Feasible s) (p : Pair s.n) :
    mean (psi s p) = 0 := by
  obtain ⟨⟨i,j⟩,h⟩ := p
  have hn := (sizes s hs).1
  have e : ∑ k ∈ univ.erase i, ∑ x : X s, entry s x i k = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have a := row_zero s hn x i
    rwa [← add_sum_erase _ _ (mem_univ i),show entry s x i i = 0 by simp [entry],zero_add] at a
  have c (k : Fin s.n) (hk : k ∈ univ.erase i) :
      ∑ x : X s, entry s x i k = ∑ x : X s, entry s x i j := by
    have g := (ne_of_mem_erase hk).symm
    simp only [entry,if_neg g,if_neg (show i ≠ j from ne_of_lt h),sum_sub_distrib,
      sum_swap (r := s.r) (d := s.d) i k j g (ne_of_lt h)]
  rw [sum_congr rfl c,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at e
  exact div_eq_zero_iff.mpr (.inl ((mul_eq_zero.mp e).resolve_left (by exact_mod_cast (show s.n-1 ≠ 0 by omega))))

end
end RHM.Pairs
