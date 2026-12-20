import RHM.Parts.P23S1
import RHM.Seats
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RHM.Parts.P25S1

open Finset
open scoped Classical

/-- Each incidence represents one configuration, one unordered move, and one
complete third seat. Its image forgets the third seat. -/
noncomputable def completeCount {I J : Type*} [Fintype J] (move : J → I) (i : I) : ℕ := by
  classical
  exact (univ.filter fun j => move j = i).card

/-- Sum the local orbit inequality, then regroup the diagonal contributions
by configuration and unordered move. -/
theorem completeOrbit_global_count {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]
    (move : J → I) (orbit : J → O) (w : I → ℝ) (mass cross energy : O → ℝ)
    (hmass : ∀ o, 0 ≤ mass o) (hlocal : ∀ o, energy o / 2 ≤ cross o)
    (hdiagonal : ∀ o, mass o * energy o = ∑ j with orbit j = o, w (move j)) :
    (∑ i, w i * (completeCount move i : ℝ)) / 2 ≤ ∑ o, mass o * cross o := by
  classical
  have hcount : ∑ i, w i * (completeCount move i : ℝ) = ∑ j, w (move j) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := move)
      (fun _ _ => mem_univ _) (fun j => w (move j))]
    refine sum_congr rfl fun i _ => ?_
    simp only [completeCount]
    rw [sum_congr rfl (fun j hj => congrArg w (mem_filter.1 hj).2),
      sum_const, nsmul_eq_mul, mul_comm]
  have henergy : ∑ o, mass o * energy o = ∑ j, w (move j) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := orbit)
      (fun _ _ => mem_univ _) (fun j => w (move j))]
    exact sum_congr rfl fun o _ => hdiagonal o
  rw [hcount, ← henergy, sum_div]
  exact sum_le_sum fun o _ => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hlocal o) (hmass o)

/-- With weights `w = μ * g²`, this uses
`a = E_* |C/N - u⁴|` and normalizes by `NS/2`. -/
theorem lower_of_complete_count {I : Type*} [Fintype I]
    (w : I → ℝ) (C : I → ℕ) {N S u T₆ : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hw : ∀ i, 0 ≤ w i) (hS_eq : S = ∑ i, w i)
    (hcount : (∑ i, w i * (C i : ℝ)) / 2 ≤ T₆) :
    let a := (∑ i, w i * |(C i : ℝ) / N - u ^ 4|) / S
    0 ≤ a ∧ u ^ 4 - a ≤ 2 * T₆ / (N * S) := by
  dsimp
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)) hS.le
  · have hterm : ∀ i, w i * (u ^ 4 - |(C i : ℝ) / N - u ^ 4|) ≤
        w i * (C i : ℝ) / N := by
      intro i
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le ((C i : ℝ) / N - u ^ 4)]) (hw i)
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => hterm i
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div, ← hS_eq] at hsum
    have hnorm := div_le_div_of_nonneg_right hsum hS.le
    rw [sub_div, mul_div_cancel_left₀ _ hS.ne', div_div] at hnorm
    exact hnorm.trans (div_le_div_of_nonneg_right (by linarith) (mul_nonneg hN.le hS.le))


open RHM P12S1 P12S2 Seats P23S1
noncomputable section
variable {n q k r : ℕ} (x : SimpleArr n q k r) (a b : Seat k r)

abbrev edges := stateEdges (family x.val x.property)
lemma present (i : Fin k) : blockVerts x.val i ∈ edges x :=
  mem_map_of_mem (f := ⟨Subtype.val, Subtype.val_injective⟩)
    (mem_family_iff.mpr ⟨i,rfl⟩ : edgeAt x i ∈ (family x.val x.property).val)

def touching (D : Finset (Fin n)) :=
  univ.filter fun c : Seat k r => ¬ Disjoint D (blockVerts x.val c.1)

theorem touching_le (D : Finset (Fin n)) : #(touching x D) ≤ D.card * (q*r) := by
  let B := fun v => univ.filter fun i => v ∈ blockVerts x.val i
  calc
    _ ≤ #(D.biUnion fun v => B v ×ˢ (univ : Finset (Fin r))) := by
      apply card_le_card
      intro c hc
      obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp (mem_filter.mp hc).2
      exact mem_biUnion.mpr ⟨v,hv,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,mem_univ _⟩⟩
    _ ≤ ∑ v ∈ D, #(B v ×ˢ (univ : Finset (Fin r))) := card_biUnion_le
    _ = _ := by simp [B,card_blocks_containing x.property]

def blocked := univ.filter fun c : Seat k r =>
  label x c ∉ residual x a ∧ insert (label x c) (residual x a) ∈ edges x

def reverseBlocked := univ.filter fun c : Seat k r =>
  label x a ∉ residual x c ∧ insert (label x a) (residual x c) ∈ edges x

def exceptions :=
  touching x (blockVerts x.val a.1 ∪ blockVerts x.val b.1) ∪
    blocked x a ∪ blocked x b ∪ reverseBlocked x a ∪ reverseBlocked x b

abbrev Δ := stateDelta (family x.val x.property)

theorem exceptions_le : #(exceptions x a b) ≤ 4*q*Δ x + 2*r^2*q := by
  have h (i : Seat k r) : #(blocked x i) ≤ q*Δ x :=
    card_append_le (labeled_seating x) (maxCodeg_spec _ _) ((labeled_seating x).card_Q i)
  have g (i : Seat k r) : #(reverseBlocked x i) ≤ q*Δ x :=
    card_link_le (labeled_seating x) (maxCodeg_spec _ _) _
  have ht := (touching_le x (blockVerts x.val a.1 ∪ blockVerts x.val b.1)).trans
    (Nat.mul_le_mul_right _ (card_union_le _ _))
  rw [card_blockVerts x.property,card_blockVerts x.property] at ht
  unfold exceptions
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add ht (h a))) (h b))) (g a))) (g b)).trans ?_)
  exact le_of_eq (by ring)


def Free : Prop := label x b ∉ blockVerts x.val a.1 ∧
  insert (label x b) (residual x a) ∉ edges x

lemma activeFree (h : Active s(a,b) x) : Free x a b := by
  refine ⟨active_out x a b h, fun he => active_absent x a b h ?_⟩
  obtain ⟨e,he,eq⟩ := mem_map.mp he
  exact (show e = (oriented x a b h).newFirst from Subtype.ext eq) ▸ he

lemma freeOutside (c : Seat k r) (h : c ∉ exceptions x a b) :
    Free x a c ∧ Free x b c ∧ Free x c a ∧ Free x c b := by
  simp only [exceptions, mem_union, not_or, touching, mem_filter, mem_univ, true_and,
    not_not, disjoint_union_left, blocked, reverseBlocked] at h
  obtain ⟨⟨⟨⟨⟨da,db⟩,ha⟩,hb⟩,ga⟩,gb⟩ := h
  have aux (i j : Seat k r) (d : Disjoint (blockVerts x.val i.1) (blockVerts x.val j.1))
      (g : ¬ (label x j ∉ residual x i ∧ insert (label x j) (residual x i) ∈ edges x)) :
      Free x i j := by
    have out : label x j ∉ blockVerts x.val i.1 :=
      fun e => disjoint_left.mp d e (label_mem x j)
    exact ⟨out, fun e => g ⟨fun m => out (mem_of_mem_erase m),e⟩⟩
  exact ⟨aux a c da ha,aux b c db hb,aux c a da.symm ga,aux c b db.symm gb⟩

def Complete (c : Seat k r) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ∀ p : Equiv.Perm (Seat k r), (∀ i, i ∉ ({a,b,c} : Finset _) → p i = i) →
    IsSimple (x.val.trans p.symm)

lemma simplePerm (D : Finset (Seat k r))
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Free x i j)
    (p : Equiv.Perm (Seat k r)) (hp : ∀ i, i ∉ D → p i = i) :
    IsSimple (x.val.trans p.symm) := by
  let y := x.val.trans p.symm
  have hv (i : Seat k r) : vertexAt y i.1 i.2 = label x (p i) := rfl
  have inside (i : Seat k r) (hi : p i ≠ i) : i ∈ D ∧ p i ∈ D :=
    ⟨Classical.byContradiction fun hn => hi (hp i hn), Classical.byContradiction fun hn => hi (p.injective (hp _ hn))⟩
  have unique (i j : Seat k r) (hi : i ∈ D) (hj : j ∈ D) (e : i.1 = j.1) : i = j := by
    by_contra ne
    exact (h i hi j hj ne).1 (e.symm ▸ label_mem x j)
  have changed (i : Seat k r) (hi : p i ≠ i) :
      blockVerts y i.1 = insert (label x (p i)) (residual x i) := by
    obtain ⟨u,v⟩ := inside i hi
    have hd : i.1 ≠ (p i).1 := fun e => hi (unique i _ u v e).symm
    refine Eq.trans ?_ (moved_first x i (p i) hd)
    apply image_congr
    intro j _
    rw [moved_vertex x i (p i) (i.1,j)]
    change label x (p (i.1,j)) = _
    by_cases e : (i.1,j) = i
    · rw [e, Equiv.swap_apply_left]
    rw [hp _ (fun m => e (unique _ _ m u rfl)), Equiv.swap_apply_of_ne_of_ne e
      (fun (he : (i.1,j) = p i) => hd (show (i.1,j).1 = (p i).1 from congrArg Prod.fst he))]
  have classify (l : Fin k) : blockVerts y l = blockVerts x.val l ∨
      ∃ i, p i ≠ i ∧ i.1 = l := by
    by_cases e : ∃ i, p i ≠ i ∧ i.1 = l
    · exact Or.inr e
    left
    apply image_congr
    intro j _
    have fix : p (l,j) = (l,j) := Classical.byContradiction fun ne => e ⟨_,ne,rfl⟩
    exact (hv (l,j)).trans (congrArg (label x) fix)
  have absent (i : Seat k r) (hi : p i ≠ i) : blockVerts y i.1 ∉ edges x := by
    rw [changed i hi]
    exact (h i (inside i hi).1 _ (inside i hi).2 (Ne.symm hi)).2
  constructor
  · intro l
    have hc : (blockVerts y l).card = r := by
      rcases classify l with e | ⟨i,hi,rfl⟩
      · rw [e,card_blockVerts x.property]
      have out := (h i (inside i hi).1 _ (inside i hi).2 (Ne.symm hi)).1
      rw [changed i hi, P23S1.residual, card_insert_of_not_mem (fun m => out (mem_of_mem_erase m)),
        card_erase_of_mem (label_mem x i),card_blockVerts x.property]
      have := i.2.isLt
      omega
    exact fun i j e => card_image_iff.mp (hc.trans (by simp : r = #(univ : Finset (Fin r))))
      (mem_univ i) (mem_univ j) e
  · intro l m e
    change blockVerts y l = blockVerts y m at e
    rcases classify l with u | ⟨i,hi,rfl⟩ <;> rcases classify m with v | ⟨j,hj,rfl⟩
    · exact x.property.2 (u.symm.trans (e.trans v))
    · exact False.elim (absent j hj (e ▸ u.symm ▸ present x l))
    · exact False.elim (absent i hi (e.symm ▸ v.symm ▸ present x m))
    rw [changed i hi,changed j hj] at e
    have mem : label x (p i) ∈ insert (label x (p j)) (residual x j) := e ▸ (mem_insert_self (label x (p i)) (residual x i))
    rcases mem_insert.mp mem with eq | hm
    · have he : p i = p j := by
        refine Classical.byContradiction fun ne => ?_
        exact (h _ (inside j hj).2 _ (inside i hi).2 (Ne.symm ne)).1 (eq.symm ▸ label_mem x (p j))
      exact congrArg Prod.fst (p.injective he)
    by_cases eq : j = p i
    · subst j
      exact False.elim (not_mem_erase _ _ hm)
    exact False.elim ((h _ (inside j hj).1 _ (inside i hi).2 eq).1 (mem_of_mem_erase hm))


theorem completeOutside (ha : Active s(a,b) x) (c : Seat k r)
    (hc : c ∉ exceptions x a b) : Complete x a b c := by
  have ab := activeFree x a b ha
  have ba := activeFree x b a (by rw [Sym2.eq_swap]; exact ha)
  obtain ⟨ac,bc,ca,cb⟩ := freeOutside x a b c hc
  have ne (i j : Seat k r) (h : Free x i j) : i ≠ j :=
    fun e => h.1 (e ▸ label_mem x i)
  refine ⟨ne _ _ ab, ne _ _ ac, ne _ _ bc, simplePerm x {a,b,c} ?_⟩
  intro i hi j hj hij
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | assumption

def C := #(univ.filter (Complete x a b))

theorem sparseCount (ha : Active s(a,b) x) :
    C x a b ≤ n*q ∧ n*q ≤ C x a b + (4*q*Δ x + 2*r^2*q) := by
  have hn : #(univ : Finset (Seat k r)) = n*q := by
    rw [card_univ, seat_count x]
  rw [← hn]
  refine ⟨card_filter_le _ _, ?_⟩
  have sub : univ ⊆ univ.filter (Complete x a b) ∪ exceptions x a b := by
    intro c _
    by_cases hc : c ∈ exceptions x a b
    · exact mem_union_right _ hc
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,completeOutside x a b ha c hc⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (exceptions_le x a b) _))


theorem sparseRate (ha : Active s(a,b) x) (hn : 0 < n) (hq : 0 < q)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |(C x a b : ℝ) / (n*q : ℝ) - (1-p)^4| ≤
      4*((Δ x : ℝ)/n) + (2*(r : ℝ)^2/n + 4*p) := by
  obtain ⟨hc,hd⟩ := sparseCount x a b ha
  have hN : (0 : ℝ) < (n:ℝ)*q := by positivity
  have hu : (C x a b : ℝ) / (n*q : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hN,one_mul]
    exact_mod_cast hc
  have hl : 1 - (C x a b : ℝ) / (n*q : ℝ) ≤
      4*((Δ x : ℝ)/n) + 2*(r:ℝ)^2/n := by
    have hh : (n:ℝ)*q ≤ C x a b + (4*(q:ℝ)*Δ x + 2*(r:ℝ)^2*q) := by exact_mod_cast hd
    rw [sub_le_comm, le_div_iff₀ hN]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [sub_mul,one_mul,add_mul,← mul_assoc (4 * _),← mul_assoc (2 * _ / _),
      mul_assoc 4,div_mul_cancel₀ _ hn',div_mul_cancel₀ _ hn']
    linarith only [hh]
  have he : (1-p)^4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hf : 1-4*p ≤ (1-p)^4 := by nlinarith [sq_nonneg (p*(p-2)),sq_nonneg p]
  have h₁ : (0:ℝ) ≤ (Δ x : ℝ)/n := by positivity
  have h₂ : (0:ℝ) ≤ 2*(r:ℝ)^2/n := by positivity
  exact abs_le.mpr ⟨by linarith only [he,hl,hp],by linarith only [hf,hu,h₁,h₂]⟩

open scoped Matrix.L2OpNorm

/-- Use any enumeration of active moves, with normalized gradient-square weights. -/
theorem sparseWeighted {I : Type*} [Fintype I] (y : I → SimpleArr n q k r)
    (u v : I → Seat k r) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∀ i, Active s(u i,v i) (y i)) (hn : 0 < n) (hq : 0 < q)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let e := ∑ i, w i * ((Δ (y i) : ℝ)/n)
    (∑ i, w i * |(C (y i) (u i) (v i) : ℝ)/(n*q : ℝ) - (1-p)^4|) ≤
      4*e + (2*(r:ℝ)^2/n + 4*p) ∧
    (∑ i, w i * (‖Fmat (edges (y i)) p (label (y i)) (residual (y i))‖ /
      (n*q : ℝ))) ≤ 2*e + 2*p := by
  dsimp only
  constructor
  · exact weighted_le_of_pointwise _ _ _ _ (fun i _ => hw i) hw1
      (fun i _ => sparseRate _ _ _ (ha i) hn hq hp hp1)
  apply weighted_le_of_pointwise _ _ _ _ (fun i _ => hw i) hw1
  intro i _
  have hN : (Fintype.card (Seat k r) : ℝ) = (n:ℝ)*q := by
    rw [seat_count (y i), Nat.cast_mul]
  have h := normF_div_le (labeled_seating (y i)) (maxCodeg_spec _ _) hp hp1 hn hN
  rw [hN,mul_div_assoc] at h
  exact h

theorem sparseLimit {ι : Type*} {l : Filter ι} (A e p invN : ι → ℝ) (r : ℕ)
    (hA : ∀ i, 0 ≤ A i) (hb : ∀ i, A i ≤ 4*e i + (2*(r:ℝ)^2*invN i + 4*p i))
    (he : Filter.Tendsto e l (nhds 0)) (hp : Filter.Tendsto p l (nhds 0))
    (hn : Filter.Tendsto invN l (nhds 0)) : Filter.Tendsto A l (nhds 0) := by
  apply squeeze_zero hA hb
  simpa using (he.const_mul 4).add ((hn.const_mul (2*(r:ℝ)^2)).add (hp.const_mul 4))

end
end RHM.Parts.P25S1
