import RHM.Counts
import RHM.Codegree
import RHM.Drift
import Mathlib.Data.Fintype.CardEmbedding

namespace RHM.Parts.P16S2
open Finset P12S1 Classical
noncomputable section
variable {ι α : Type*} [Fintype ι] [Fintype α] {n q k r : ℕ}

/-- Postcomposition by a transposition preserves the injection measure. -/
lemma marginal (j : ι) (f : α → ℝ) :
    (Fintype.card α : ℝ) * (∑ a : ι ↪ α, f (a j)) =
      (Fintype.card (ι ↪ α) : ℝ) * ∑ v, f v := by
  have h (u v : α) :
      (∑ a : ι ↪ α, if a j = u then (1:ℝ) else 0) =
      ∑ a : ι ↪ α, if a j = v then (1:ℝ) else 0 := by
    let e : (ι ↪ α) ≃ (ι ↪ α) :=
      { toFun := fun a => a.trans (Equiv.swap u v).toEmbedding
        invFun := fun a => a.trans (Equiv.swap u v).toEmbedding
        left_inv := by intro a; ext; simp
        right_inv := by intro a; ext; simp }
    refine Fintype.sum_equiv e _ _ fun a => ?_
    have he : e a j = v ↔ a j = u := by
      change Equiv.swap u v (a j) = v ↔ _
      rw [Equiv.apply_eq_iff_eq_symm_apply]
      simp
    simp only [he]
  have hc (u : α) :
      (Fintype.card α : ℝ) * (∑ a : ι ↪ α, if a j = u then (1:ℝ) else 0) =
        Fintype.card (ι ↪ α) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    conv_lhs => arg 2; ext v; rw [h u v]
    rw [sum_comm]
    simp
  rw [show (∑ a : ι ↪ α, f (a j)) =
      ∑ a : ι ↪ α, ∑ u, (if a j = u then (1:ℝ) else 0)*f u by simp,
    sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl fun u _ => by rw [← sum_mul,← mul_assoc,hc]

def hit (e B : Edge n r) : ℝ := if e = B then 1 else 0

lemma hit_bound (label : α ↪ Fin n) (j : ι) (e : (ι ↪ α) → Edge n r)
    (hf : ∀ a, label (a j) ∈ (e a).val) (B : Edge n r) :
    (Fintype.card α : ℝ) * (∑ a, hit (e a) B) ≤
      (Fintype.card (ι ↪ α) : ℝ) * r := by
  let f := fun u => if label u ∈ B.val then (1:ℝ) else 0
  have h (a : ι ↪ α) : hit (e a) B ≤ f (a j) := by
    by_cases he : e a = B
    · simp [hit,he,f,he ▸ hf a]
    · simp [hit,he,f]; split <;> norm_num
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)).trans ?_
  rw [marginal]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card_of_injOn label (fun u hu => (mem_filter.mp hu).2)
    label.injective.injOn).trans B.property.le

open Seats P12S2 Counts

def change (z y : State n r q) (e : Edge n r) : ℝ :=
  if (e ∈ z.val ↔ e ∈ y.val) then 0 else 1

lemma alternatives {z : State n r q} (a : AcceptedSwitch z) (e : Edge n r)
    (h : ¬ (e ∈ z.val ↔ e ∈ a.destination.val)) :
    e = a.proposal.first ∨ e = a.proposal.second ∨
    e = a.proposal.newFirst ∨ e = a.proposal.newSecond := by
  by_contra! he
  apply h
  change _ ↔ e ∈ a.proposal.updated
  simp [OrientedSwitch.updated,he.1,he.2.1,he.2.2.1,he.2.2.2]

lemma change_bound {z : State n r q} (a : AcceptedSwitch z) (e : Edge n r) :
    change z a.destination e ≤ hit e a.proposal.first + hit e a.proposal.second +
      hit e a.proposal.newFirst + hit e a.proposal.newSecond := by
  unfold change hit
  split
  · positivity
  · next h =>
      rcases alternatives a e h with h|h|h|h <;> rw [if_pos h] <;>
        split_ifs <;> norm_num

variable (x : SimpleArr n q k r)

def after (t : Sym2 (Seat k r)) := if Active t x then dest x t else family x.val x.property

lemma total_edge (e : Edge n r) :
    (∑ t, change (family x.val x.property) (after x t) e) ≤
      2 * (r:ℝ) * (n * (q:ℝ)) := by
  let S := firstInputMoves x e ∪ newFirstOutputMoves x e
  have h (t : Sym2 (Seat k r)) :
      change (family x.val x.property) (after x t) e ≤ if t ∈ S then 1 else 0 := by
    unfold change
    split
    · split <;> norm_num
    next hn =>
      have ht : Active t x := by
        by_contra h
        simp [after,h] at hn
      rw [after,if_pos ht] at hn
      obtain ⟨a,ha,hp⟩ := hasProposal x (dest x t) ⟨t,ht,rfl⟩
      rw [← ha] at hn
      change s((selectedSeats x a).1,(selectedSeats x a).2) = t at hp
      have hf : s((selectedSeats x a.flip).1,(selectedSeats x a.flip).2) = t := by
        rw [selectedSeats_flip,Sym2.eq_swap]; exact hp
      suffices t ∈ S by simp [this]
      rcases alternatives a e hn with h|h|h|h
      · exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h.symm⟩,hp⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨a.flip,mem_filter.mpr ⟨mem_univ _,h.symm⟩,hf⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h.symm⟩,hp⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a.flip,mem_filter.mpr ⟨mem_univ _,h.symm⟩,hf⟩)
  refine (sum_le_sum (s := univ) fun t _ => h t).trans ?_
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  have hS : S.card ≤ 2 * r * (n*q) :=
    (card_union_le _ _).trans ((Nat.add_le_add (firstInputMoves_card_le x e)
      (newFirstOutputMoves_card_le x e)).trans (by ring_nf; exact le_rfl))
  exact_mod_cast hS

variable {E : Type*} [Fintype E]
  (edge : E → (ι ↪ α) → Edge n r)
  (test : (ι ↪ α) → (E → Prop) → Prop)

/-- Any Boolean test on the pattern edges, including mixed present/absent patterns. -/
def score (z : State n r q) (a : ι ↪ α) : ℝ :=
  if test a (fun i => edge i a ∈ z.val) then 1 else 0

def avg (z : State n r q) := mean (score edge test z)

omit [Fintype ι] [Fintype α] in
lemma score_diff (z y : State n r q) (a : ι ↪ α) :
    |score edge test z a - score edge test y a| ≤ ∑ i, change z y (edge i a) := by
  have h (i : E) : 0 ≤ change z y (edge i a) := by unfold change; split <;> norm_num
  by_cases he : ∀ i, edge i a ∈ z.val ↔ edge i a ∈ y.val
  · have eq : (fun i => edge i a ∈ z.val) = fun i => edge i a ∈ y.val :=
      funext fun i => propext (he i)
    simp only [score,eq,sub_self,abs_zero]
    exact sum_nonneg fun i _ => h i
  obtain ⟨i,hi⟩ := not_forall.mp he
  refine le_trans ?_ (single_le_sum (f := fun j => change z y (edge j a))
    (fun j _ => h j) (mem_univ i))
  simp only [change,if_neg hi]
  unfold score
  split_ifs <;> norm_num

lemma avg_diff (z y : State n r q) :
    |avg edge test z - avg edge test y| ≤
      (∑ i, ∑ a, change z y (edge i a)) / Fintype.card (ι ↪ α) := by
  unfold avg mean
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card (ι ↪ α)) : (0:ℝ) ≤ _),← sum_sub_distrib,sum_comm
    (f := fun i a => change z y (edge i a))]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun a _ => score_diff edge test z y a)) (Nat.cast_nonneg _)

lemma gradient_abs (f : State n r q → ℝ) (t : Sym2 (Seat k r)) :
    |gradient f t x| = |f (family x.val x.property) - f (after x t)| := by
  by_cases ht : Active t x <;> simp [gradient,grad,after,ht,dest]

theorem total_change :
    (∑ t, |gradient (avg edge test) t x|) ≤
      Fintype.card E * (2 * (r:ℝ) * (n * (q:ℝ))) := by
  simp_rw [gradient_abs]
  refine (sum_le_sum fun t _ => avg_diff edge test (family x.val x.property)
    (after x t)).trans ?_
  rw [← sum_div,sum_comm]
  have h (i : E) : (∑ t, ∑ a, change (family x.val x.property) (after x t) (edge i a)) ≤
      Fintype.card (ι ↪ α) * (2 * (r:ℝ) * (n * (q:ℝ))) := by
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun a _ => total_edge x (edge i a))
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _))
  simp only [sum_const,card_univ,nsmul_eq_mul]
  by_cases hc : Fintype.card (ι ↪ α) = 0
  · rw [hc,Nat.cast_zero,div_zero]; positivity
  rw [div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

lemma one_edge {z : State n r q} (p : AcceptedSwitch z) (label : α ↪ Fin n)
    (e : (ι ↪ α) → Edge n r) (j : ι) (hf : ∀ a, label (a j) ∈ (e a).val) :
    (Fintype.card α : ℝ) * (∑ a, change z p.destination (e a)) ≤
      4 * ((Fintype.card (ι ↪ α) : ℝ) * r) := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => change_bound p (e a))
    (Nat.cast_nonneg _)).trans ?_
  simp only [sum_add_distrib,mul_add]
  have h := hit_bound label j e hf
  linarith only [h p.proposal.first,h p.proposal.second,h p.proposal.newFirst,h p.proposal.newSecond]

theorem one_step (label : α ↪ Fin n) (hn : 0 < n)
    (large : n ≤ 2 * Fintype.card α)
    (free : ∀ i, ∃ j : ι, ∀ a, label (a j) ∈ (edge i a).val)
    (t : Sym2 (Seat k r)) :
    |gradient (avg edge test) t x| ≤ 8 * (Fintype.card E : ℝ) * r / n := by
  rw [gradient_abs]
  by_cases ht : Active t x
  · rw [after,if_pos ht]
    obtain ⟨p,hp,_⟩ := hasProposal x (dest x t) ⟨t,ht,rfl⟩
    rw [← hp]
    refine (avg_diff edge test _ _).trans ?_
    by_cases hc : Fintype.card (ι ↪ α) = 0
    · rw [hc,Nat.cast_zero,div_zero]; positivity
    have h (i : E) :
        (n:ℝ) * (∑ a, change (family x.val x.property) p.destination (edge i a)) ≤
        8 * ((Fintype.card (ι ↪ α) : ℝ) * r) := by
      obtain ⟨j,hf⟩ := free i
      have H := one_edge p label (edge i) j hf
      have L : (n:ℝ) ≤ 2 * Fintype.card α := by exact_mod_cast large
      refine (mul_le_mul_of_nonneg_right L (sum_nonneg fun a _ => ?_)).trans ?_
      · unfold change; split <;> norm_num
      · linarith
    have H := sum_le_sum (s := univ) fun i _ => h i
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at H
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [H]
  · rw [after,if_neg ht,sub_self,abs_zero]; positivity

theorem square_change (label : α ↪ Fin n) (hn : 0 < n)
    (large : n ≤ 2 * Fintype.card α)
    (free : ∀ i, ∃ j : ι, ∀ a, label (a j) ∈ (edge i a).val) :
    (∑ t, gradient (avg edge test) t x ^ 2) ≤
      (8 * (Fintype.card E : ℝ) * r / n) *
      (Fintype.card E * (2 * (r:ℝ) * (n * (q:ℝ)))) := by
  simpa only [one_mul] using Drift.square_sum_le_variation univ (fun _ => 1)
    (fun t => gradient (avg edge test) t x) (8 * (Fintype.card E : ℝ) * r / n) (Fintype.card E * (2 * (r:ℝ) * (n * (q:ℝ)))) (by positivity) (fun _ _ => zero_le_one)
    (fun t _ => one_step x edge test label hn large free t)
    (by simpa only [one_mul] using total_change x edge test)

end
end RHM.Parts.P16S2
