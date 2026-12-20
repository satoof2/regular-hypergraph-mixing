import RHM.Counts
import RHM.Parts.P14S4

namespace RHM.Squares
open Seats P12S1 P12S2 Counts Finset Classical Parts.P14S4
noncomputable section
variable {n q k r : ℕ}
variable (x : SimpleArr n q k r) (t s : Sym2 (Seat k r))

lemma rawOutput (ht : Active t x) (e : Edge n r) (he : e ∈ outputEdges x t) :
    ∃ i ∈ blocks t, blockVerts (swapArr t x.val) i = e.val := by
  induction t using Sym2.ind with
  | _ a b =>
    rw [outputEdges_eq_newEdges x _ ht (accepted x a b ht)
      (by simp [seatPairOf,recovered])] at he
    have d := active_blocks x a b ht
    simp only [newEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨a.1,by simp [blocks,endpoints],moved_first x a b d⟩
    refine ⟨b.1,by simp [blocks,endpoints],?_⟩
    rw [Sym2.eq_swap]
    exact moved_first x b a d.symm

lemma untouched (y : Arr n q k r) (i : Fin k) (hi : i ∉ blocks t) :
    blockVerts (swapArr t y) i = blockVerts y i := by
  induction t using Sym2.ind with
  | _ a b =>
    simp [blocks,endpoints] at hi
    unfold blockVerts
    apply image_congr
    intro j _
    have ha : (i,j) ≠ a := fun h => hi.1 (congrArg Prod.fst h)
    have hb : (i,j) ≠ b := fun h => hi.2 (congrArg Prod.fst h)
    simp [vertexAt,swapArr,seatSwap_mk,Equiv.swap_apply_of_ne_of_ne ha hb]

lemma failure_iff (ht : Active t x) (hs : Active s x)
    (d : Disjoint (blocks t) (blocks s)) :
    failed x t s ↔ 0 < (outputEdges x t ∩ outputEdges x s).card := by
  constructor
  · intro hf
    by_contra hn
    have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_not_pos hn))
    apply hf.2.2.2
    induction t using Sym2.ind with
    | _ a b =>
      induction s using Sym2.ind with
      | _ c l =>
        rw [outputEdges_eq_newEdges x _ ht (accepted x a b ht) (by simp [seatPairOf,recovered]),
          outputEdges_eq_newEdges x _ hs (accepted x c l hs) (by simp [seatPairOf,recovered])] at dis
        simp only [blocks,endpoints,Sym2.lift_mk,image_insert,image_singleton] at d
        simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or] at d
        simp only [newEdges,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or] at dis
        have h := active_after_other_swap x a b c l ht hs
          (Ne.symm d.1.1) (Ne.symm d.2.1) (Ne.symm d.1.2) (Ne.symm d.2.2)
          (Ne.symm dis.1.1) (Ne.symm dis.2.1) (Ne.symm dis.1.2) (Ne.symm dis.2.2)
        have z := (active_iff _ _).mp h |>.1
        rw [act_of_simple ht.choose] at z
        exact z
  · intro hc
    obtain ⟨e,he⟩ := card_pos.mp hc
    obtain ⟨i,hi,ei⟩ := rawOutput x t ht e (mem_inter.mp he).1
    obtain ⟨j,hj,ej⟩ := rawOutput x s hs e (mem_inter.mp he).2
    refine ⟨ht,hs,d,fun h => disjoint_left.mp d hi (?_ : i ∈ blocks s)⟩
    suffices i = j by rwa [this]
    apply h.2
    rw [untouched s _ i (disjoint_left.mp d hi),ei,
      commute t s (blockSeats t s d),untouched t _ j (disjoint_left.mp d.symm hj),ej]

def K (r q : ℕ) : ℝ := 2 + (r : ℝ)*r + 4*r*q

lemma coefficient (f : State n r q → ℝ) :
    failureTerm f x t s + (outputExcess x t s : ℝ) * gradient f t x * gradient f s x =
      ((outputEdges x t ∩ outputEdges x s).card : ℝ) * gradient f t x * gradient f s x := by
  by_cases ht : Active t x
  · by_cases hs : Active s x
    · rw [failureTerm, outputExcess]
      have hd := inputEdges_disjoint_iff_blocks x t s ht hs
      by_cases d : Disjoint (blocks t) (blocks s)
      · rw [if_pos (hd.mpr d)]
        by_cases h : failed x t s
        · rw [if_pos h,Nat.cast_sub ((failure_iff x t s ht hs d).mp h)]
          push_cast
          ring
        have hz := Nat.eq_zero_of_not_pos (mt (failure_iff x t s ht hs d).mpr h)
        simp [h,hz]
      simp [d,failed,mt hd.mp d]
    simp [failureTerm,failed,hs,inactive_zero f x s hs]
  simp [failureTerm,failed,ht,inactive_zero f x t ht]

lemma gram {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (O : A → Finset B) (g : A → ℝ) :
    0 ≤ ∑ i, ∑ j, ((O i ∩ O j).card : ℝ) * g i * g j := by
  let v (b : B) (i : A) := if b ∈ O i then g i else 0
  have iden (i j : A) : ((O i ∩ O j).card : ℝ) * g i * g j =
      ∑ b, v b i * v b j := by
    have h : ∀ b, v b i * v b j = if b ∈ O i ∩ O j then g i * g j else 0 := by
      intro b
      by_cases hi : b ∈ O i <;> by_cases hj : b ∈ O j <;> simp [v,hi,hj]
    simp_rw [h]
    rw [← sum_filter]
    rw [show (univ.filter fun b => b ∈ O i ∩ O j) = O i ∩ O j by ext; simp]
    simp [mul_assoc]
  simp_rw [iden]
  simp_rw [show ∀ i, (∑ j, ∑ b, v b i * v b j) = ∑ b, ∑ j, v b i * v b j from
    fun i => sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro b _
  simp_rw [← mul_sum,← sum_mul]
  exact mul_self_nonneg _

lemma average_lower {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (g : A → B → ℝ) (c : ℝ)
    (h : ∀ a, -c * (∑ b, g a b ^ 2) ≤ u a) :
    -c * mean (fun a => ∑ b, g a b ^ 2) ≤ mean u := by
  unfold mean
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

lemma F_lower (f : State n r q → ℝ) (hr : 2 ≤ r) :
    -K r q * S (k := k) f ≤ F k f := by
  apply average_lower _ (fun y i => gradient f i y)
  intro y
  let g := fun i => gradient f i y
  have h := gram (outputEdges y) g
  simp only [show ∀ i j, ((outputEdges y i ∩ outputEdges y j).card : ℝ) * g i * g j =
    failureTerm f y i j + (outputExcess y i j : ℝ) * g i * g j from
      fun i j => (coefficient y i j f).symm, sum_add_distrib] at h
  have z := (le_abs_self _).trans (outputExcess_quadratic_abs_le y g hr)
  unfold K
  dsimp [g] at *
  linarith

theorem expand (f : State n r q → ℝ) (hr : 2 ≤ r) {N : ℝ}
    (hN : 0 < N) (hS : 0 < S (k := k) f) :
    Z₀ (k := k) f - S (k := k) f + M (k := k) f - K r q * S (k := k) f +
      N*S (k := k) f*J N f hN hS/2 ≤ inner (L (k := k) f) (L (k := k) f) := by
  linarith [Parts.P14S4.expand f hN hS,F_lower (k := k) f hr]

def partners (a : Seat k r) :=
  (((univ : Finset (Fin r)).erase a.2) ×ˢ (univ : Finset (Seat k r))).image
    (fun z => s((a.1,z.1),z.2))

include x in
lemma partner_card (a : Seat k r) : (partners a).card ≤ (r-1)*(n*q) := by
  have hc : Fintype.card (Seat k r) = n*q := by
    simpa [Token] using Fintype.card_congr x.val.symm
  unfold partners
  apply card_image_le.trans
  rw [card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,hc,Fintype.card_fin]

lemma partner_mem (a : Seat k r) (ha : a ∉ endpoints s) (hb : a.1 ∈ blocks s) :
    s ∈ partners a := by
  induction s using Sym2.ind with
  | _ b c =>
    change a ∉ ({b,c} : Finset _) at ha
    simp only [mem_insert,mem_singleton,not_or] at ha
    simp only [blocks,endpoints,Sym2.lift_mk,image_insert,image_singleton,
      mem_insert,mem_singleton] at hb
    unfold partners
    rcases hb with h | h
    · exact mem_image.mpr ⟨(b.2,c),mem_product.mpr ⟨mem_erase.mpr
        ⟨fun he => ha.1 (Prod.ext h he.symm),mem_univ _⟩,mem_univ _⟩,by simp [h]⟩
    exact mem_image.mpr ⟨(c.2,b),mem_product.mpr ⟨mem_erase.mpr
      ⟨fun he => ha.2 (Prod.ext h he.symm),mem_univ _⟩,mem_univ _⟩,by simp only [h]; exact Sym2.eq_swap⟩

lemma bad_count :
    (univ.filter (badPair x t)).card ≤ 2*(r-1)*(n*q) := by
  induction t using Sym2.ind with
  | _ a b =>
    have sub : univ.filter (badPair x s(a,b)) ⊆ partners a ∪ partners b := by
      intro i hi
      obtain ⟨_,_,_,d,hd,_⟩ := mem_filter.mp hi
      obtain ⟨j,hj,hji⟩ := Finset.not_disjoint_iff.mp hd
      simp only [blocks,endpoints,Sym2.lift_mk,image_insert,image_singleton,
        mem_insert,mem_singleton] at hj
      apply mem_union.mpr
      rcases hj with rfl | rfl
      · exact Or.inl (partner_mem i a (disjoint_left.mp d (by simp [endpoints])) hji)
      exact Or.inr (partner_mem i b (disjoint_left.mp d (by simp [endpoints])) hji)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [mul_assoc,two_mul]
    exact Nat.add_le_add (partner_card x a) (partner_card x b)

lemma bad_symm (h : badPair x t s) : badPair x s t := by
  obtain ⟨a,b,d,e,z⟩ := h
  exact ⟨b,a,d.symm,disjoint_comm.not.mp e,by rwa [← commute t s d]⟩

def N (n q : ℕ) : ℝ := (n : ℝ)*q

lemma M_lower (f : State n r q → ℝ) (hr : 2 ≤ r) :
    -(2*((r : ℝ)-1)*N n q)*S (k := k) f ≤ M (k := k) f := by
  apply average_lower _ (fun y i => gradient f i y)
  intro y
  let E := fun i j => if badPair y i j then (1 : ℝ) else 0
  have symm : ∀ i j, E i j = E j i := by
    intro i j
    exact if_congr ⟨bad_symm y i j,bad_symm y j i⟩ rfl rfl
  have row (i) : ∑ j, E i j ≤ 2*((r : ℝ)-1)*N n q := by
    unfold E N
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have h := Nat.cast_le (α := ℝ) |>.mpr (bad_count y i)
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at h
    exact h
  have h := neg_le_of_abs_le (excess_quadratic_abs_le E (fun i => gradient f i y) _
    symm (by intros; unfold E; split <;> simp) row)
  simpa [E,ite_mul,neg_mul] using h


variable (f : State n r q → ℝ)

theorem J_nonneg {D : ℝ} (hD : 0 < D) (hS : 0 < S (k := k) f) :
    0 ≤ J D f hD hS := by
  unfold J mean
  apply div_nonneg _ (mul_pos hD hS).le
  apply div_nonneg _ (by positivity)
  change 0 ≤ ∑ y : SimpleArr n q k r, localEnergy f y
  rw [energySum]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have h := sum_grad_mul_grad (restrictedInv (n := n) (q := q) i) (gradient f i) (gradient f i) j
  simp only [← sq] at h
  have hn : 0 ≤ ∑ y : SimpleArr n q k r, delta f y i j ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold delta at hn ⊢
  linarith

theorem L_zero (h : S (k := k) f = 0) : L f x = 0 := by
  haveI : Nonempty (SimpleArr n q k r) := ⟨x⟩
  unfold S mean at h
  have hc : (Fintype.card (SimpleArr n q k r) : ℝ) ≠ 0 := by positivity
  have z := (div_eq_zero_iff.mp h).resolve_right hc
  have zx := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp z x (mem_univ _)
  unfold L
  apply sum_eq_zero
  intro i hi
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp zx i hi)

theorem normalized (hr : 2 ≤ r) (hN : 0 < N n q) (hS : 0 < S (k := k) f) :
    J (N n q) f hN hS - 4*((r : ℝ)-1) - 2*(1+K r q)/N n q ≤
      2*inner (L (k := k) f) (L (k := k) f)/(N n q*S (k := k) f) := by
  have hz : 0 ≤ Z₀ (k := k) f := by
    unfold Z₀ mean
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply (le_div_iff₀ (mul_pos hN hS)).mpr
  rw [sub_mul,← mul_assoc (2*(1+K r q)/N n q),div_mul_cancel₀ _ hN.ne']
  linarith only [hz, Squares.expand f hr hN hS,M_lower (k := k) f hr]

theorem largeJ (hr : 2 ≤ r) (hq : 1 ≤ q) (hn : 3+r*r+4*r ≤ n)
    (hN : 0 < N n q) (hS : 0 < S (k := k) f)
    (hj : 4*(r : ℝ)+4 < J (N n q) f hN hS) {p : ℝ} (hp : 0 ≤ p) :
    (1-p)^3 ≤ 2*inner (L (k := k) f) (L (k := k) f)/(N n q*S (k := k) f) := by
  have ha : 3+(r : ℝ)*r+4*r ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : 2*(1+K r q)/N n q ≤ 2 := by
    apply (div_le_iff₀ hN).mpr
    unfold K N
    nlinarith only [mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ q by positivity),
      mul_nonneg (show 0 ≤ 3+(r : ℝ)*r by positivity) (sub_nonneg.mpr hb)]
  have hd : (1-p)^3 ≤ 1 := by
    nlinarith only [mul_nonneg hp (sq_nonneg (p-3/2)),hp]
  linarith only [normalized f hr hN hS,hj,hc,hd]

end
end RHM.Squares
