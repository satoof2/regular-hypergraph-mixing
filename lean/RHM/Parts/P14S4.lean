import RHM.Seats
import RHM.Parts.P14S1
import Mathlib.Tactic.Linarith

namespace RHM.Parts.P14S4
open RHM Seats P12S1 P12S2 Finset Classical
noncomputable section
variable {n q k r : ℕ}
variable (f : State n r q → ℝ) (x : (SimpleArr n q k r)) (t s : (Sym2 (Seat k r)))

theorem inactive_zero (h : ¬ Active t x) : gradient f t x = 0 := by
  simp [gradient, grad, h]

theorem diagonal_zero (a : Seat k r) : u f x a a = 0 := by
  apply inactive_zero
  intro h
  exact active_blocks x a a h rfl

lemma endpoint_mem (a : Seat k r) : a ∈ endpoints t ↔ a ∈ t := by
  induction t using Sym2.ind with
  | _ b c => change a ∈ ({b,c} : Finset _) ↔ _
             simp [Sym2.mem_iff]

lemma incident (a : Seat k r) (g : (Sym2 (Seat k r)) → ℝ) :
    ∑ b, g s(a,b) = ∑ t : (Sym2 (Seat k r)), if a ∈ endpoints t then g t else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun b _ => s(a,b))
  · intro b _
    simp [endpoint_mem]
  · intro b _ c _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro t ht
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ((endpoint_mem t a).mp (mem_filter.mp ht).2)
    exact ⟨b,mem_univ _,rfl⟩
  · intros; rfl

/-- Each non-diagonal pair contributes at both endpoints. -/
theorem orientedSquares :
    ∑ a, ∑ b, u f x a b ^ 2 = 2 * ∑ t, gradient f t x ^ 2 := by
  unfold u
  simp_rw [incident _ (fun i => gradient f i x ^ 2)]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  induction i using Sym2.ind with
  | _ a b =>
    change (∑ _ ∈ ({a,b} : Finset _), gradient f s(a,b) x ^ 2) = _
    by_cases h : a = b
    · subst b
      have hz : gradient f s(a,a) x = 0 := diagonal_zero f x a
      simp [hz]
    simp [h,two_mul]

/-- The common endpoint counts a shared pair once and a repeated move twice. -/
lemma incidence :
    (∑ a, if a ∈ endpoints t then
      (if a ∈ endpoints s then gradient f t x * gradient f s x else 0) else 0) =
    gradient f t x * gradient f s x +
      (if t = s then gradient f t x ^ 2 else 0) -
      (if Disjoint (endpoints t) (endpoints s) then gradient f t x * gradient f s x else 0) := by
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter]
  by_cases e : t = s
  · subst s
    induction t using Sym2.ind with
    | _ a b =>
      change (∑ i ∈ ({a,b} : Finset _), if i ∈ ({a,b} : Finset _) then _ else _) = _
      have hn : ¬ Disjoint (endpoints s(a,b)) (endpoints s(a,b)) :=
        fun h => disjoint_left.mp h (show a ∈ endpoints s(a,b) by simp [endpoint_mem]) (by simp [endpoint_mem])
      by_cases h : a = b
      · subst b
        have hz : gradient f s(a,a) x = 0 := diagonal_zero f x a
        simp [hz]
      rw [if_neg hn]
      simp [h, sq]
  rw [if_neg e]
  by_cases d : Disjoint (endpoints t) (endpoints s)
  · rw [if_pos d, sum_eq_zero (fun i hi => if_neg (disjoint_left.mp d hi))]
    ring
  rw [if_neg d]
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp d
  rw [sum_eq_single_of_mem a ha, if_pos hb]
  · ring
  intro b bt ne
  apply if_neg
  intro bs
  exact e ((Sym2.mem_and_mem_iff ne |>.mp ⟨(endpoint_mem t b).mp bt,
    (endpoint_mem t a).mp ha⟩).trans ((Sym2.mem_and_mem_iff ne).mp
      ⟨(endpoint_mem s b).mp bs,(endpoint_mem s a).mp hb⟩).symm)


lemma triple {A B : Type} [Fintype A] [Fintype B] (g : A → B → B → ℝ) :
    ∑ a, ∑ i, ∑ j, g a i j = ∑ i, ∑ j, ∑ a, g a i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def cross := if Disjoint (endpoints t) (endpoints s) then gradient f t x * gradient f s x else 0

theorem shared :
    (L f x)^2 = (∑ a, z f x a ^ 2) - (∑ t, gradient f t x ^ 2) +
      ∑ t, ∑ s, cross f x t s := by
  have hz (a : Seat k r) : z f x a ^ 2 =
      ∑ t, ∑ s, if a ∈ endpoints t then
        (if a ∈ endpoints s then gradient f t x * gradient f s x else 0) else 0 := by
    unfold z u
    rw [sq, incident a (fun t => gradient f t x), sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  simp_rw [hz]
  rw [triple]
  simp_rw [incidence, sum_sub_distrib, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul, L, sq, cross]
  ring

theorem commute (d : Disjoint (endpoints t) (endpoints s)) (y : Arr n q k r) :
    swapArr s (swapArr t y) = swapArr t (swapArr s y) := by
  induction t using Sym2.ind with
  | _ a b =>
    induction s using Sym2.ind with
    | _ c e =>
      change Disjoint ({a,b} : Finset _) {c,e} at d
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at d
      ext i : 1
      change Equiv.swap c e (Equiv.swap a b (y i)) = Equiv.swap a b (Equiv.swap c e (y i))
      rw [← (Equiv.swap c e).injective.swap_apply a b (y i),
        Equiv.swap_apply_of_ne_of_ne d.1.1 d.1.2,
        Equiv.swap_apply_of_ne_of_ne d.2.1 d.2.2]

lemma inv : act t (act t x) = x := by
  by_cases h : IsSimple (swapArr t x.val)
  · have hr : IsSimple (swapArr t (act t x).val) := by
      rw [act_of_simple h]
      exact (swapArr_swapArr t x.val).symm ▸ x.property
    apply Subtype.ext
    rw [act_of_simple hr]
    simp only [act_of_simple h, swapArr_swapArr]
  simp [act,h]

def Full : Prop := IsSimple (swapArr t x.val) ∧ IsSimple (swapArr s x.val) ∧
  IsSimple (swapArr s (swapArr t x.val))

lemma flipFull (d : Disjoint (endpoints t) (endpoints s)) (h : Full x t s) :
    Full x s t := ⟨h.2.1,h.1,by rw [← commute t s d]; exact h.2.2⟩

lemma moveFull (h : Full x t s) : Full (act t x) t s := by
  rw [act_of_simple h.1]
  unfold Full
  simp only [swapArr_swapArr]
  exact ⟨x.property,h.2.2,h.2.1⟩


lemma moveSecond (d : Disjoint (endpoints t) (endpoints s)) (h : Full x t s) :
    Full (act s x) t s :=
  flipFull _ s t d.symm (moveFull _ s t (flipFull x t s d h))

lemma commuteAct (d : Disjoint (endpoints t) (endpoints s)) (h : Full x t s) :
    act s (act t x) = act t (act s x) := by
  apply Subtype.ext
  rw [act_of_simple (moveFull x t s h).2.1,
    act_of_simple (moveSecond x t s d h).1]
  simp only [act_of_simple h.1,
    act_of_simple h.2.1, commute t s d]

def value := f (family x.val x.property)

lemma diff (h : IsSimple (swapArr t x.val)) :
    gradient f t x = value f x - value f (act t x) := by
  by_cases a : Active t x
  · simp [gradient,grad,a,value]
  rw [inactive_zero f x t a]
  have e := not_not.mp (fun ne => a ((active_iff t x).mpr ⟨h,ne⟩))
  simp [value,e]

def corner := if Full x t s then gradient f t x * gradient f s x else 0

lemma average (d : Disjoint (endpoints t) (endpoints s)) :
    (corner f x t s + corner f (act t x) t s + corner f (act s x) t s +
      corner f (act s (act t x)) t s) / 4 =
    if Full x t s then (gradient f t x - gradient f t (act s x)) ^ 2 / 4 else 0 := by
  have ht (y : SimpleArr n q k r) : Full (act t y) t s ↔ Full y t s :=
    ⟨fun h => inv y t ▸ moveFull _ t s h, moveFull _ t s⟩
  have hs (y : SimpleArr n q k r) : Full (act s y) t s ↔ Full y t s :=
    ⟨fun h => inv y s ▸ moveSecond _ t s d h, moveSecond _ t s d⟩
  simp only [corner,hs,ht]
  by_cases h : Full x t s
  · have b := moveFull x t s h
    have c := moveSecond x t s d h
    have e := moveSecond _ t s d b
    simp only [if_pos h, diff f x t h.1, diff f x s h.2.1,
      diff f _ t b.1, diff f _ s b.2.1, diff f _ t c.1, diff f _ s c.2.1,
      diff f _ t e.1, diff f _ s e.2.1]
    simp only [inv]
    rw [commuteAct x t s d h]
    simp only [inv, commuteAct x t s d h]
    exact P14S1.corner_cross_mean _ _ _ _
  simp [h]

lemma sumAct (g : SimpleArr n q k r → ℝ) :
    ∑ x, g (act t x) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm (f := act t) (fun y => inv y t)) g

theorem sumCorner (d : Disjoint (endpoints t) (endpoints s)) :
    ∑ x, corner f x t s = ∑ x : SimpleArr n q k r,
      if Full x t s then (gradient f t x - gradient f t (act s x)) ^ 2 / 4 else 0 := by
  simp_rw [← average f _ t s d]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sumAct t (fun y => corner f (act s y) t s), sumAct t (fun y => corner f y t s),
    sumAct s (fun y => corner f y t s)]
  ring


lemma blockSeats (h : Disjoint (blocks t) (blocks s)) :
    Disjoint (endpoints t) (endpoints s) :=
  disjoint_left.mpr fun _ a b => disjoint_left.mp h (mem_image_of_mem Prod.fst a)
    (mem_image_of_mem Prod.fst b)

lemma eligibleFull (h : eligible x t s) : Full x t s := by
  have a := ((active_iff s x).mp h.2.1).1
  have b := ((active_iff t (act s x)).mp h.2.2.2).1
  rw [act_of_simple a] at b
  exact flipFull x s t (blockSeats t s h.2.2.1).symm
    ⟨a,((active_iff t x).mp h.1).1,b⟩

def restricted (i : Sym2 (Seat k r)) (y : SimpleArr n q k r) := eligible y t i

lemma restrictedInv :
    IsInvolutiveOnActive (act (n := n) (q := q)) (restricted t) := by
  intro i y h
  change eligible y t i at h
  refine ⟨⟨h.2.2.2,(isInvolutiveOnActive i y h.2.1).1,h.2.2.1,?_⟩,inv y i⟩
  rw [inv]
  exact h.1

def delta := grad act (restricted t) (gradient f t) s x

lemma retained :
    ∑ x, delta f x t s ^ 2 ≤ 4 * ∑ x, (if Disjoint (endpoints t) (endpoints s)
      then corner f x t s else 0) := by
  by_cases d : Disjoint (endpoints t) (endpoints s)
  · simp only [if_pos d, sumCorner f t s d, mul_sum]
    apply sum_le_sum
    intro y _
    by_cases h : eligible y t s
    · simp only [delta,grad,restricted,if_pos h,if_pos (eligibleFull y t s h)]
      exact le_of_eq (by ring)
    simp only [delta,grad,restricted,if_neg h]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    split <;> positivity
  have hn (y : SimpleArr n q k r) : ¬ eligible y t s :=
    fun h => d (blockSeats t s h.2.2.1)
  simp [d,delta,grad,restricted,hn]

def failed : Prop := Active t x ∧ Active s x ∧ Disjoint (blocks t) (blocks s) ∧
  ¬ IsSimple (swapArr s (swapArr t x.val))

def failureTerm := if failed x t s then gradient f t x * gradient f s x else 0
def badTerm := if badPair x t s then gradient f t x * gradient f s x else 0

def F (k : ℕ) (g : State n r q → ℝ) :=
  mean (fun y : SimpleArr n q k r => ∑ i, ∑ j, failureTerm g y i j)

lemma partition :
    cross f x t s = (if Disjoint (endpoints t) (endpoints s) then corner f x t s else 0)
      + badTerm f x t s + failureTerm f x t s := by
  unfold cross corner badTerm failureTerm badPair failed Full
  by_cases a : Active t x
  · by_cases b : Active s x
    · have p := ((active_iff t x).mp a).1
      have q := ((active_iff s x).mp b).1
      by_cases h : Disjoint (blocks t) (blocks s)
      · by_cases j : IsSimple (swapArr s (swapArr t x.val)) <;>
          simp [a,b,p,q,h,blockSeats t s h,j]
      by_cases j : IsSimple (swapArr s (swapArr t x.val)) <;>
        simp [a,b,p,q,h,j]
    simp [inactive_zero f x s b]
  simp [inactive_zero f x t a]


lemma pairBound :
    (∑ x, gradient f t x * delta f x t s) / 2 +
      (∑ x, badTerm f x t s) + (∑ x, failureTerm f x t s) ≤ ∑ x, cross f x t s := by
  simp_rw [partition, sum_add_distrib]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have h := retained f t s
  simp only [sq, delta, sum_grad_mul_grad (restrictedInv t)] at h
  unfold delta
  linarith only [h]

def localEnergy :=
  ∑ i, gradient f i x * L_t (fun y j => eligible y i j) (gradient f i) x

lemma energySum :
    ∑ x : SimpleArr n q k r, localEnergy f x =
      ∑ t, ∑ s, ∑ x : SimpleArr n q k r, gradient f t x * delta f x t s := by
  unfold localEnergy L_t
  simp only [mul_sum]
  exact triple (fun y i j => gradient f i y * delta f y i j)

lemma total :
    (∑ x : SimpleArr n q k r, localEnergy f x) / 2 +
      (∑ x : SimpleArr n q k r, ∑ t, ∑ s, badTerm f x t s) +
      (∑ x : SimpleArr n q k r, ∑ t, ∑ s, failureTerm f x t s) ≤
      (∑ x : SimpleArr n q k r, ∑ t, ∑ s, cross f x t s) := by
  rw [energySum, triple (badTerm f), triple (failureTerm f), triple (cross f)]
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    simpa only [div_eq_mul_inv, sum_mul, ← sum_add_distrib] using pairBound f i j

theorem expand {N : ℝ} (hN : 0 < N) (hS : 0 < S (k := k) f) :
    Z₀ (k := k) f - S (k := k) f + N * S (k := k) f * J N f hN hS / 2 +
      M (k := k) f + F k f ≤ inner (L (k := k) f) (L (k := k) f) := by
  unfold J
  rw [mul_div_cancel₀ _ (mul_pos hN hS).ne']
  have h := div_le_div_of_nonneg_right (total (k := k) f)
    (show (0 : ℝ) ≤ Fintype.card (SimpleArr n q k r) by positivity)
  unfold inner Z₀ S M F mean
  simp only [← sq, shared, sum_add_distrib, sum_sub_distrib]
  unfold localEnergy badTerm at h
  simp only [add_div, sub_div] at h ⊢
  rw [div_right_comm] at h
  rw [add_assoc, add_assoc, ← add_assoc _ (_ / _) (_ / _)]
  exact add_le_add le_rfl h

end
end RHM.Parts.P14S4
