import RHM.Parts.P16S1
import RHM.Parts.P16S2

namespace RHM.Observables
open Finset P12S1 P12S2 Seats Counts Parts.P16S2 Drift Classical
noncomputable section

export RHM.Parts.P16S1 (moveLap_mul moveLap_sq moveLap_sq_le moveLap_sub_const)
export RHM.Parts.P16S2 (one_step total_change square_change)

variable {n q k r : ℕ} (x : SimpleArr n q k r)

def ind (e : Edge n r) (y : State n r q) : ℝ := if e ∈ y.val then 1 else 0

lemma grad_ind (e : Edge n r) (t : Sym2 (Seat k r)) :
    |gradient (ind e) t x| = change (family x.1 x.2) (after x t) e := by
  rw [gradient_abs]
  unfold ind change
  split_ifs <;> norm_num <;> tauto

theorem simultaneous (e h : Edge n r) (hne : e ≠ h) (hr : 2 ≤ r) :
    (∑ t, |gradient (ind e) t x * gradient (ind h) t x|) ≤
      (r:ℝ)*r + r*q := by
  let S := twoEdgesChangeMoves x e h
  have H (t : Sym2 (Seat k r)) :
      |gradient (ind e) t x * gradient (ind h) t x| ≤ if t ∈ S then 1 else 0 := by
    rw [abs_mul,grad_ind,grad_ind]
    by_cases ht : Active t x
    · rw [after,if_pos ht]
      obtain ⟨a,ha,hp⟩ := hasProposal x (dest x t) ⟨t,ht,rfl⟩
      rw [← ha]
      unfold change
      split
      · rw [zero_mul]; split <;> norm_num
      next u =>
        split
        · rw [mul_zero]; split <;> norm_num
        next v =>
          have hs : t ∈ S := mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,
            fun w => u (iff_of_eq w),fun w => v (iff_of_eq w)⟩,hp⟩
          simp [hs]
    · simp [after,ht,change]; split <;> norm_num
  refine (sum_le_sum (s := univ) fun t _ => H t).trans ?_
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast twoEdgesChangeMoves_card_le x e h hne hr

theorem product (U V : State n r q → ℝ) :
    L (fun y => U y * V y) x = U (family x.1 x.2) * L V x +
      V (family x.1 x.2) * L U x - ∑ t, gradient U t x * gradient V t x := by
  unfold L
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : Active t x <;> simp [gradient,grad,ht]
  ring

theorem square (U : State n r q → ℝ) :
    L (fun y => U y ^ 2) x = 2 * U (family x.1 x.2) * L U x -
      ∑ t, gradient U t x ^ 2 := by
  simp only [sq,product]
  ring

theorem product_error (U V : State n r q → ℝ) {δ N M : ℝ} (hn : 0 < N)
    (hd : 0 ≤ δ) (hu : ∀ t, |gradient U t x| ≤ δ)
    (hv : (∑ t, |gradient V t x|) / N ≤ M) :
    |L (fun y => U y * V y) x - (U (family x.1 x.2) * L V x +
      V (family x.1 x.2) * L U x)| / N ≤ δ * M := by
  rw [product,sub_right_comm,sub_self,zero_sub,abs_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hd)
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu t) (abs_nonneg _)

theorem edge_error (e h : Edge n r) (hne : e ≠ h) (hr : 2 ≤ r)
    (hn : 0 < n) (hq : 0 < q) :
    |∑ t, gradient (ind e) t x * gradient (ind h) t x| / ((n:ℝ)*q) ≤
      ((r:ℝ)*r + r)/n := by
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (simultaneous x e h hne hr)) (by positivity : (0:ℝ) ≤ n*(q:ℝ))).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1
    (sq_nonneg (r:ℝ))) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

section Rates
variable {X T : Type*} [Fintype X] [Fintype T]
  (go : T → X → X) (A : T → X → Prop) (N : ℝ)

def rate : Kernel X := fun z y =>
  ∑ t, if A t z ∧ go t z = y then 1/N else 0

lemma rate_sum (z : X) (f : X → ℝ) :
    ∑ y, rate go A N z y * f y = (∑ t, if A t z then f (go t z) else 0) / N := by
  simp only [rate,sum_mul]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : A t z <;> simp [ht,ite_mul,div_eq_mul_inv,mul_comm]

lemma rate_gen (f : X → ℝ) (z : X) :
    gen (rate go A N) f z = (∑ t, if A t z then f z - f (go t z) else 0) / N :=
  rate_sum go A N z (fun y => f z - f y)

omit [Fintype X] in
lemma rate_symm (h : IsInvolutiveOnActive go A) (z y : X) :
    rate go A N z y = rate go A N y z := by
  have rev (t : T) (a b : X) (u : A t a ∧ go t a = b) : A t b ∧ go t b = a :=
    u.2 ▸ h t a u.1
  exact sum_congr rfl fun t _ => if_congr ⟨rev t z y,rev t y z⟩ rfl rfl

omit [Fintype X] in
lemma rate_mono (B : T → X → Prop) (h : ∀ t z, B t z → A t z)
    (hn : 0 < N) (z y : X) : rate go B N z y ≤ rate go A N z y := by
  refine sum_le_sum fun t _ => ?_
  split
  · next u => rw [if_pos ⟨h t z u.1,u.2⟩]
  · split <;> positivity

omit [Fintype X] in
lemma rate_step (z y : X) (h : 0 < rate go A N z y) :
    ∃ t, A t z ∧ go t z = y := by
  by_contra hn
  have u : ∀ t, ¬ (A t z ∧ go t z = y) := fun t p => hn ⟨t,p⟩
  simp [rate,u] at h

lemma rate_loss (B : T → X → Prop) (h : ∀ t z, B t z → A t z) (z : X) :
    ∑ y, (rate go A N z y - rate go B N z y) =
      ((univ.filter fun t => A t z ∧ ¬ B t z).card : ℝ) / N := by
  have m (P : T → X → Prop) := rate_sum go P N z (fun _ => 1)
  simp only [mul_one] at m
  rw [sum_sub_distrib,m A,m B,← sub_div,← sum_sub_distrib]
  congr 1
  calc
    _ = ∑ t, if A t z ∧ ¬ B t z then (1:ℝ) else 0 := by
      refine sum_congr rfl fun t _ => ?_
      by_cases b : B t z
      · simp [b,h t z b]
      · simp [b]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end Rates

section Laws
local notation "X" => SimpleArr n q k r
local notation "T" => Sym2 (Seat k r)
variable {H I : Type*} [Fintype H] [Fintype I] [Nonempty I]

def mass (v : X → H → ℝ) := mean fun z => ∑ h, v z h ^ 2

def law (v : X → H → ℝ) (F : X → ℝ) :=
  (mean fun z => ∑ h, v z h ^ 2 * F z) / mass v

def energy (N : ℝ) (A : X → H → T → Prop) (v : X → H → ℝ) :=
  (mean fun z => ∑ h, v z h * L_t (fun y t => A y h t) (fun y => v y h) z) /
    (N * mass v)

structure Bounds (Y : State n r q → I → ℝ) (R B : X → ℝ) (N δ V b C : ℝ) : Prop where
  step : ∀ z : X, ∀ i t, |gradient (fun y => Y y i) t z| ≤ δ
  variation : ∀ z : X, ∀ i, (∑ t, |gradient (fun y => Y y i) t z|) / N ≤ V
  upper : ∀ z i, Y (family z.1 z.2) i ≤ R z
  attain : ∀ z, ∃ i, Y (family z.1 z.2) i = R z
  drift : ∀ z i, b*R z-C*(R z-Y (family z.1 z.2) i)-B z ≤ L (fun y => Y y i) z / N

def jump (t : T) (z : X × H) : X × H := (act t z.1,z.2)
def full (t : T) (z : X × H) := Active t z.1
def keep (A : X → H → T → Prop) (t : T) (z : X × H) := A z.1 z.2 t

omit [Fintype H] in
lemma keep_rev (A : X → H → T → Prop)
    (sub : ∀ z h t, A z h t → Active t z)
    (rev : ∀ z h t, A z h t → A (act t z) h t) :
    IsInvolutiveOnActive jump (keep A) := by
  rintro t ⟨z,h⟩ ht
  exact ⟨rev z h t ht,Prod.ext (isInvolutiveOnActive t z (sub z h t ht)).2 rfl⟩

lemma sum_mean (f : X → H → ℝ) :
    (∑ z : X × H, (1 / (Fintype.card X : ℝ)) * f z.1 z.2) =
      mean (fun z => ∑ h, f z h) := by
  rw [← mul_sum,Fintype.sum_prod_type,mean,one_div,inv_mul_eq_div]



set_option maxHeartbeats 1200000 in
theorem maximum {Y : State n r q → I → ℝ} {R B : X → ℝ} {N δ V b C l : ℝ} {D K : ℝ} (hb : Bounds Y R B N δ V b C) (hn : 0 < N) (hl : 0 < l) (hd : 0 ≤ δ)
    (v : X → H → ℝ) (A : X → H → T → Prop)
    (sub : ∀ z h t, A z h t → Active t z)
    (rev : ∀ z h t, A z h t → A (act t z) h t)
    (loss : ∀ z h, v z h ≠ 0 →
      ((univ.filter fun t => Active t z ∧ ¬ A z h t).card : ℝ) / N ≤ D)
    (hm : 0 < mass v) (he : energy N A v ≤ K) :
    b * law v R ≤ law v (fun z => |B z|) + K/l +
      max C 0 * (Real.log (Fintype.card I)/l) + cost l δ V D := by
  let μ := fun _ : X × H => 1 / (Fintype.card X : ℝ)
  let w := fun z : X × H => v z.1 z.2
  let c := rate (jump (H := H) (n := n) (q := q) (k := k) (r := r)) full N
  let d := rate jump (keep A) N
  let U := fun z : X × H => Y (family z.1.1 z.1.2)
  have hsub : ∀ t z, keep A t z → full t z := fun t z => sub z.1 z.2 t
  have hw (F : X → ℝ) :
      (∑ z, μ z*w z^2*F z.1) / mass v = law v F := by
    simp only [μ,w,mul_assoc]
    exact congrArg (· / mass v) (sum_mean (fun z h => v z h^2*F z))
  have en : (∑ z, μ z*w z*gen d w z) / mass v = energy N A v := by
    have e (z : X × H) : gen d w z =
        L_t (fun y t => A y z.2 t) (fun y => v y z.2) z.1 / N := rate_gen _ _ _ _ _
    simp only [μ,w,e,← mul_div_assoc,← sum_div]
    unfold energy mean
    simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum]
    ring
  have Hm := weighted_maximum_finite μ w (fun z => R z.1) (fun z => B z.1)
    c d U l δ V D b C hl hd (fun _ => by unfold μ; positivity)
    (fun z y => sum_nonneg fun t _ => by split <;> positivity)
    (fun z y => congrArg (μ z * ·) (rate_symm jump _ N (keep_rev A sub rev) z y))
    (rate_mono jump full N _ hsub hn)
    (by
      intro z i y hy
      obtain ⟨t,ht,rfl⟩ := rate_step _ _ _ _ _ hy
      have h := hb.step z.1 i t
      rw [gradient,grad,if_pos (show Active t z.1 from ht)] at h
      exact h)
    (by
      intro z i
      rw [show c = rate jump full N from rfl,rate_sum]
      refine le_trans (le_of_eq ?_) (hb.variation z.1 i)
      congr 1
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : Active t z.1 <;> simp [full,gradient,grad,ht,U,jump])
    (by
      intro z hz
      rw [show c = rate jump full N from rfl, show d = rate jump (keep A) N from rfl,
        rate_loss _ _ _ _ hsub]
      exact loss z.1 z.2 hz)
    (fun z => hb.upper z.1) (fun z => hb.attain z.1)
    (by
      intro z _ i
      rw [show c = rate jump full N from rfl,rate_gen]
      exact hb.drift z.1 i)
    (mass v) (sum_mean (fun z h => v z h^2)).symm hm
  rw [hw R,hw (fun z => |B z|),en] at Hm
  exact Hm.trans (add_le_add (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right he hl.le)) le_rfl) le_rfl)

lemma eligible_rev (z : X) (t s : T) (h : eligible z t s) : eligible (act s z) t s := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f⟩ := isInvolutiveOnActive s z b
  exact ⟨d,e,c,by rw [f]; exact a⟩

def Deleted (z : X) (t : T) := univ.filter fun s => Active s z ∧ ¬ eligible z t s

theorem maximum_star {Y : State n r q → I → ℝ} {R B : X → ℝ} {N δ V b C l : ℝ} {D : ℝ} (hb : Bounds Y R B N δ V b C) (hn : 0 < N) (hl : 0 < l)
    (hd : 0 ≤ δ) (f : State n r q → ℝ) (hs : 0 < S (k := k) f)
    (hj : J N f hn hs ≤ 4*(r:ℝ)+4)
    (loss : ∀ z : X, ∀ t, Active t z → ((Deleted z t).card : ℝ) / N ≤ D) :
    b * E_star f hs (fun z _ => R z) ≤ E_star f hs (fun z _ => |B z|) +
      (4*(r:ℝ)+4)/l + max C 0 * (Real.log (Fintype.card I)/l) + cost l δ V D := by
  refine maximum hb hn hl hd (fun z t => gradient f t z) eligible
    (fun _ _ _ h => h.2.1) eligible_rev ?_ hs hj
  intro z t ht
  apply loss z t
  by_contra ha
  exact ht (by simp [gradient,grad,ha])

def psiEnergy (N : ℝ) (v : X → H → ℝ) :=
  energy N (fun z _ t => Active t z) v

theorem maximum_psi {Y : State n r q → I → ℝ} {R B : X → ℝ} {N δ V b C l : ℝ} {K : ℝ} (hb : Bounds Y R B N δ V b C) (hn : 0 < N) (hl : 0 < l)
    (hd : 0 ≤ δ) (v : X → H → ℝ) (hm : 0 < mass v) (he : psiEnergy N v ≤ K) :
    b * law v R ≤ law v (fun z => |B z|) + K/l +
      max C 0 * (Real.log (Fintype.card I)/l) + cost l δ V 0 := by
  refine maximum hb hn hl hd v (fun z _ t => Active t z) (fun _ _ _ h => h)
    (fun z _ t h => (isInvolutiveOnActive t z h).1) ?_ hm he
  intro z h _
  simp

theorem maximum_uniform [Nonempty X] {Y : State n r q → I → ℝ} {R B : X → ℝ} {N δ V b C l : ℝ} (hb : Bounds Y R B N δ V b C) (hn : 0 < N)
    (hl : 0 < l) (hd : 0 ≤ δ) :
    b * mean R ≤ mean (fun z => |B z|) +
      max C 0 * (Real.log (Fintype.card I)/l) + cost l δ V 0 := by
  let v := fun (_ : X) (_ : Unit) => (1:ℝ)
  have hm : mass v = 1 := by
    have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
    simp [mass,mean,v,hc]
  have he : psiEnergy N v ≤ 0 := by simp [psiEnergy,energy,L_t,v,mean]
  simpa [law,hm,v] using maximum_psi hb hn hl hd v (by rw [hm]; norm_num) he


/-- Transport a legal proposal across a move on disjoint blocks. -/
lemma transport (z y : X) (a b : Seat k r) (ht : Active s(a,b) z)
    (ea : edgeAt y a.1 = edgeAt z a.1) (eb : edgeAt y b.1 = edgeAt z b.1)
    (va : label y a = label z a) (vb : label y b = label z b)
    (ha : (oriented z a b ht).newFirst ∉ (family y.1 y.2).val)
    (hb : (oriented z a b ht).newSecond ∉ (family y.1 y.2).val) :
    Active s(a,b) y := by
  let p := oriented z a b ht
  let u : OrientedSwitch n r q (family y.1 y.2) :=
    ⟨p.first,p.second,mem_family_iff.mpr ⟨a.1,ea⟩,mem_family_iff.mpr ⟨b.1,eb⟩,
     p.distinct,p.u,p.v,p.u_mem,p.v_mem,p.u_out,p.v_out⟩
  let w : AcceptedSwitch (family y.1 y.2) := ⟨u,ha,hb⟩
  exact (realizes y a b w (selectedSeats_eq_of_data y w a b ea eb va vb)).1

lemma avoid_input (z : X) (a c d : Seat k r) (hs : Active s(c,d) z)
    (h : s(c,d) ∉ firstInputMoves z (edgeAt z a.1)) : a.1 ≠ c.1 ∧ a.1 ≠ d.1 := by
  have aux (u v : Seat k r) (hu : Active s(u,v) z) (eq : s(u,v) = s(c,d)) (he : a.1 = u.1) :
      False := by
    apply h
    refine mem_image.mpr ⟨accepted z u v hu,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact congrArg (edgeAt z) he.symm
    · rw [recovered]; exact eq
  exact ⟨aux c d hs rfl,aux d c (by rw [Sym2.eq_swap]; exact hs) Sym2.eq_swap⟩

lemma avoid_output (z : X) (s : T) (hs : Active s z) (e : Edge n r)
    (he : e ∉ (family z.1 z.2).val) (h : s ∉ newFirstOutputMoves z e) :
    e ∉ (dest z s).val := by
  obtain ⟨p,hy,hp⟩ := hasProposal z (dest z s) ⟨s,hs,rfl⟩
  rw [← hy]
  intro hm
  apply h
  rcases (accepted_creates_iff p e he).mp hm with u|u
  · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,u.symm⟩,hp⟩
  · refine mem_image.mpr ⟨p.flip,mem_filter.mpr ⟨mem_univ _,u.symm⟩,?_⟩
    rw [selectedSeats_flip,Sym2.eq_swap]
    exact hp

theorem deleted_card (z : X) (t : T) (ht : Active t z) :
    (Deleted z t).card ≤ 4*r*(n*q) := by
  induction t using Sym2.inductionOn with
  | _ a b =>
    let p := accepted z a b ht
    refine le_trans (card_le_card ?_) (four_edge_incidence_count_le z
      (edgeAt z a.1) (edgeAt z b.1) p.proposal.newFirst p.proposal.newSecond)
    intro s
    induction s using Sym2.inductionOn with
    | _ c d =>
      intro h
      obtain ⟨hs,hn⟩ := (mem_filter.mp h).2
      by_contra hm
      simp only [mem_union,not_or] at hm
      obtain ⟨ac,ad⟩ := avoid_input z a c d hs hm.1.1
      obtain ⟨bc,bd⟩ := avoid_input z b c d hs hm.1.2
      have ea := edgeAt_after_other_swap z c d hs a.1 ac ad
      have va := label_after_other_swap z c d hs a ac ad
      have eb := edgeAt_after_other_swap z c d hs b.1 bc bd
      have vb := label_after_other_swap z c d hs b bc bd
      apply hn
      refine ⟨ht,hs,?_,transport z _ a b ht ea eb va vb
        (avoid_output z _ hs _ p.first_absent hm.2.1)
        (avoid_output z _ hs _ p.second_absent hm.2.2)⟩
      change Disjoint (({a,b} : Finset (Seat k r)).image Prod.fst)
        (({c,d} : Finset (Seat k r)).image Prod.fst)
      simp [disjoint_left,ac,ad,bc,bd]

theorem star (s : Parameters) {Y : State s.n s.r s.d → I → ℝ}
    {R B : SimpleArr s.n s.d k s.r → ℝ} {δ V b C l : ℝ}
    (hb : Bounds Y R B s.N δ V b C) (hn : 0 < s.N) (hdq : s.d = s.q)
    (hl : 0 < l) (hd : 0 ≤ δ) (f : State s.n s.r s.d → ℝ)
    (hs : 0 < S (k := k) f) (hj : J s.N f (by exact_mod_cast hn) hs ≤ 4*(s.r:ℝ)+4) :
    b * E_star f hs (fun z _ => R z) ≤ E_star f hs (fun z _ => |B z|) +
      (4*(s.r:ℝ)+4)/l + max C 0 * (Real.log (Fintype.card I)/l) +
      cost l δ V (4*s.r) := by
  refine maximum_star hb (by exact_mod_cast hn) hl hd f hs hj ?_
  intro z t ht
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < s.N)]
  have h := deleted_card z t ht
  have eq : s.n*s.d = s.N := by rw [hdq]; rfl
  rw [eq] at h
  exact_mod_cast h

end Laws
end
end RHM.Observables
