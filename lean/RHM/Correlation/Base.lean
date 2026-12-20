import RHM.Observables
import RHM.Parts.P20S1
import RHM.Parts.P20S4

namespace RHM.Correlation
open Finset P12S1 Seats P17S1 P20S1 Codegree Observables Classical
noncomputable section
variable (s : Parameters) {k : ℕ}
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "Z" => SimpleArr s.n s.d k s.r
local notation "T" => Fin (s.r-1) → Fin s.n

def centered (i : A) (a : T) (x : X) := linkInd (edgeSets x) i a - s.p

lemma full (e : Edge s.n s.r) (x : X) :
    C s.r e.val x = ind e x := by
  have h : (edgeSets x).filter (fun u => e.val ⊆ u) =
      (edgeSets x).filter (fun u => u = e.val) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun ⟨hu,hs⟩ => ⟨hu,(eq_of_subset_of_card_le hs
      (by rw [edgeSets_card x u hu,e.property])).symm⟩,
      fun ⟨hu,he⟩ => ⟨hu,he ▸ Subset.rfl⟩⟩
  simp [C,Y,edgeCount,h,filter_eq',Codegree.edge_mem,ind]
  split <;> simp

def exactAction (i : A) (a : T) (x : X) : ℝ :=
  let I := insert i (univ.image a)
  if Function.Injective a ∧ i ∉ univ.image a then
    ∑ u ∈ I, (∑ v ∈ univ \ I, w s x u v *
      (C s.r I x - C s.r (insert v (I.erase u)) x)) / s.n
  else 0

lemma action (hA : 0 < s.A) (z : Z) (i : A) (a : T) :
    L (centered s i a) z / s.N = exactAction s i a (family z.val z.property) := by
  unfold exactAction
  dsimp only
  split
  · rename_i h
    rw [← seat_codegree_drift s hA]
    congr 1
    have hr : 0 < s.r := by
      by_contra! hn
      simp [Parameters.A, Nat.eq_zero_of_le_zero hn] at hA
    let e : Edge s.n s.r := ⟨insert i (univ.image a), by
      rw [card_insert_of_not_mem h.2,card_image_of_injective _ h.1,card_univ,Fintype.card_fin]
      omega⟩
    have he : centered s i a = fun x => C s.r e.val x - s.p := by
      funext x
      rw [full]
      unfold centered linkInd ind
      by_cases he : e ∈ x.val
      · have hm := (Codegree.edge_mem (x := x) e).mpr he
        change insert i (univ.image a) ∈ edgeSets x at hm
        simp [he,h.1,h.2,hm]
      · have hm := mt (Codegree.edge_mem (x := x) e).mp he
        change insert i (univ.image a) ∉ edgeSets x at hm
        simp [he,h.1,h.2,hm]
    rw [he]
    simp only [L,gradient,P12S2.grad,sub_sub_sub_cancel_right]
    rfl
  · rename_i h
    have hz (x : X) : centered s i a x = 0 - s.p := by
      unfold centered linkInd
      rw [if_neg (fun j => h ⟨j.1,j.2.1⟩)]
    simp [L,gradient,P12S2.grad,hz]

lemma product_good (hr : 2 ≤ s.r) (hn : 0 < s.n) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) (z : Z) (i j : A) (hij : i ≠ j) (a : T) :
    let x := family z.val z.property
    |L (fun y => centered s i a y * centered s j a y) z / s.N -
      (centered s i a x * exactAction s j a x + centered s j a x * exactAction s i a x)| ≤
        ((s.r:ℝ)*s.r + s.r)/s.n := by
  intro x
  rw [product, ← action s hA z j a, ← action s hA z i a]
  dsimp only [x]
  rw [sub_div,add_div,mul_div_assoc,mul_div_assoc,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_div,abs_of_nonneg (show (0:ℝ) ≤ s.N by positivity)]
  by_cases h : Function.Injective a ∧ i ∉ univ.image a ∧ j ∉ univ.image a
  · have hc (u : A) (hu : u ∉ univ.image a) : (insert u (univ.image a)).card = s.r := by
      rw [card_insert_of_not_mem hu,card_image_of_injective _ h.1,card_univ,Fintype.card_fin]
      omega
    let e : Edge s.n s.r := ⟨_,hc i h.2.1⟩
    let b : Edge s.n s.r := ⟨_,hc j h.2.2⟩
    have ne : e ≠ b := by
      intro he
      have hi : i ∈ e.val := mem_insert_self _ _
      rw [he] at hi
      exact h.2.1 ((mem_insert.mp hi).resolve_left hij)
    have eq (u : A) (hu : u ∉ univ.image a) (t : Sym2 (Seat k s.r)) :
        gradient (centered s u a) t z = gradient (ind ⟨_,hc u hu⟩) t z := by
      have he (y : X) : centered s u a y = ind ⟨_,hc u hu⟩ y - s.p := by
        simp [centered,linkInd,h.1,hu,ind,← Codegree.edge_mem]
      simp only [gradient,P12S2.grad,he,sub_sub_sub_cancel_right]
    simp_rw [eq i h.2.1,eq j h.2.2]
    simpa only [Parameters.N,Nat.cast_mul,hd] using edge_error z e b ne hr hn (by rw [hd]; exact hq)
  · have zero (u : A) (hu : ¬ (Function.Injective a ∧ u ∉ univ.image a))
        (t : Sym2 (Seat k s.r)) : gradient (centered s u a) t z = 0 := by
      have hz (y : X) : centered s u a y = 0 - s.p := by
        unfold centered linkInd
        rw [if_neg (fun p => hu ⟨p.1,p.2.1⟩)]
      simp [gradient,P12S2.grad,hz]
    by_cases hi : Function.Injective a ∧ i ∉ univ.image a
    · have hj : ¬ (Function.Injective a ∧ j ∉ univ.image a) :=
        fun hj => h ⟨hi.1,hi.2,hj.2⟩
      simp only [zero j hj,mul_zero,sum_const_zero,abs_zero,zero_div]
      positivity
    · simp only [zero i hi,zero_mul,sum_const_zero,abs_zero,zero_div]
      positivity

open Parts.P20S2

lemma L_mean {α : Type} [Fintype α] (z : Z) (F : α → X → ℝ) :
    L (fun y => mean fun a => F a y) z / s.N =
    mean (fun a => L (F a) z / s.N) := by
  have e (t : Sym2 (Seat k s.r)) :
      gradient (fun y => mean fun a => F a y) t z =
      mean (fun a => gradient (F a) t z) := by
    by_cases ht : P12S2.Active t z
    · simp only [gradient,P12S2.grad,if_pos ht,mean_sub]
    · simp [gradient,P12S2.grad,ht,mean]
  unfold L
  simp_rw [e]
  unfold mean
  simp only [← sum_div]
  rw [sum_comm, div_right_comm]

def restricted (x : X) (i j : A) :=
  mean fun a : T => centered s i a x * exactAction s j a x +
    centered s j a x * exactAction s i a x

theorem corr_restricted (hr : 2 ≤ s.r) (hn : 0 < s.n) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) (z : Z) (i j : A) (hij : i ≠ j) :
    |L (fun y => corrB (edgeSets y) s.r s.p i j) z / s.N -
      restricted s (family z.val z.property) i j| ≤ ((s.r:ℝ)*s.r+s.r)/s.n := by
  letI : NeZero s.n := ⟨hn.ne'⟩
  let F := fun (a : T) (y : X) => centered s i a y * centered s j a y
  change |L (fun y => mean fun a => F a y) z / s.N - _| ≤ _
  rw [L_mean s z F,restricted,← mean_sub]
  refine (abs_mean_le _).trans ?_
  exact (mean_le_mean (fun a => product_good s hr hn hq hd hA z i j hij a)).trans_eq
    (mean_const _)

open Parts.P20S4

lemma pair_count (x : X) {i j : A} (hij : i ≠ j) :
    edgeCount (edgeSets x) {i,j} ≤ s.n ^ (s.r-2) := by
  let I : Finset A := {i,j}
  let D := (edgeSets x).filter (I ⊆ ·)
  have h (e : Finset A) (he : e ∈ D) : I ⊆ e := (mem_filter.mp he).2
  have hc : I.card = 2 := by simp [I,hij]
  have hi : Set.InjOn (fun e => e \ I) (↑D : Set (Finset A)) := by
    intro e he b hb eq
    exact (sdiff_union_of_subset (h e he)).symm.trans
      ((congrArg (· ∪ I) eq).trans (sdiff_union_of_subset (h b hb)))
  change D.card ≤ _
  rw [← card_image_of_injOn hi]
  have hs : D.image (fun e => e \ I) ⊆ powersetCard (s.r-2) univ := by
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_sdiff (h e he),hc,edgeSets_card x e (mem_filter.mp he).1]⟩
  refine (card_le_card hs).trans ?_
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

def B (x : X) := corrB (edgeSets x) s.r s.p

theorem weight (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) {i j : A} (hij : i ≠ j) :
    |w s x i j - (1-s.p)| ≤ |B s x i j| / η + (s.n:ℝ)^(s.r-2) / s.q := by
  have ht := state_common_link_weight_identity x (by omega : 0 < s.d) hij
  dsimp only at ht
  simp only [hd] at ht
  change w s x i j = 1-s.p-B s x i j/s.p-(edgeCount (edgeSets x) {i,j} : ℝ)/s.q at ht
  rw [ht,show ∀ a b c : ℝ, a-b-c-a = -(b+c) by intros; ring,abs_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (hη.trans_le hp)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hη hp
  · rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (edgeCount (edgeSets x) {i,j} : ℝ)/s.q)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast pair_count s x hij) (by positivity)

theorem diag_zero (hd : s.d = s.q) (z : Z) (i : A) :
    L (fun x => B s x i i) z = 0 := by
  have eq (x : X) : B s x i i = s.p*(1-s.p) := by
    simpa only [B,Parameters.p,hd] using state_corrB_diag x i
  simp [L,gradient,P12S2.grad,eq]

theorem replace_weight (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p)
    (F : A → A → ℝ) (hf : ∀ i j, |F i j| ≤ 1) (hz : ∀ i, F i i = 0)
    [NeZero s.n] :
    |mean (fun i => mean fun j => (w s x i j - (1-s.p)) * F i j)| ≤
      Real.sqrt (sqMean (B s x)) / η + (s.n:ℝ)^(s.r-2) / s.q := by
  let d := (s.n:ℝ)^(s.r-2) / s.q
  have point (i j : A) :
      |(w s x i j - (1-s.p)) * F i j| ≤ (1/η)*|B s x i j| + d := by
    by_cases h : i = j
    · subst j
      rw [hz,mul_zero,abs_zero]
      unfold d
      positivity
    rw [abs_mul,one_div,inv_mul_eq_div]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf i j)).trans (weight s x hd hq hη hp h)
  have cs := abs_weighted_mean_le_sqrt (fun _ : A × A => (1:ℝ))
    (fun z => |B s x z.1 z.2|) (by simp)
  simp only [one_mul,sq_abs] at cs
  rw [mean_pair (fun i j => |B s x i j|),mean_pair (fun i j => B s x i j ^ 2)] at cs
  refine (abs_mean_le _).trans ((mean_le_mean (fun i =>
    (abs_mean_le _).trans (mean_le_mean (point i)))).trans ?_)
  simp only [mean_add,mean_const_mul,mean_const]
  rw [one_div,inv_mul_eq_div]
  exact add_le_add (div_le_div_of_nonneg_right ((le_abs_self _).trans cs) hη.le) le_rfl

lemma diagonal_cost [NeZero s.n] (i : A) (e : A → ℝ) (c d : ℝ)
    (hc : 0 ≤ c) (ho : ∀ j, i ≠ j → |e j| ≤ c) (hi : |e i| ≤ d) :
    |mean e| ≤ c + d / s.n := by
  have h (j : A) : |e j| ≤ c + if i = j then d else 0 := by
    by_cases he : i = j
    · subst j; simpa using hi.trans (le_add_of_nonneg_left hc)
    · simpa [he] using ho j he
  refine (abs_mean_le _).trans ((mean_le_mean h).trans_eq ?_)
  rw [mean_add,mean_const]
  simp [mean]

def incoming (x : X) (i j : A) := mean fun l => w s x i l * B s x j l

def loss (x : X) (i j : A) (c : ℝ) :=
  |restricted s x i j - (leftAct (K s x) (B s x) i j +
    rightAct (K s x) (B s x) i j + c * B s x i j)|

lemma K_split (x : X) (u : A → ℝ) (i : A) :
    K s x u i = mean (w s x i) * u i - mean (fun l => w s x i l * u l) := by
  simp only [K,mean,Fintype.card_fin,mul_sub,sum_sub_distrib,← sum_mul,sub_div]
  ring

theorem signed [NeZero s.n] (hr : 2 ≤ s.r) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) (z : Z) (i j : A) (hij : i ≠ j)
    (σ c M : ℝ) (hσ : |σ| = 1)
    (hm : ∀ l, mean (fun u => B s (family z.val z.property) l u ^ 2) ≤ M) :
    let x := family z.val z.property
    (mean (w s x i) + mean (w s x j) + c) * (σ * B s x i j) -
      (((s.r:ℝ)*s.r+s.r)/s.n + loss s x i j c + 2 * Real.sqrt M) ≤
    σ * (L (fun y => B s y i j) z / s.N) := by
  intro x
  have hw := state_w_abs_le_one s x hq
  refine signed_entry_drift_lower hσ (incoming_le_sqrt_max hm _ (hw i) j)
    (incoming_le_sqrt_max hm _ (hw j) i) ?_
  have sym (a b : A) : B s x a b = B s x b a :=
    gram_symm (fun u t => centered s u t x) a b
  have eq : (mean (w s x i) + mean (w s x j) + c) * B s x i j -
      incoming s x i j - incoming s x j i =
      leftAct (K s x) (B s x) i j + rightAct (K s x) (B s x) i j + c * B s x i j := by
    rw [leftAct,rightAct]
    have he : (fun l => B s x l j) = B s x j := funext fun l => sym l j
    rw [he,K_split,K_split,← sym i j]
    unfold incoming
    ring
  change |_ - (_ - incoming s x i j - incoming s x j i)| ≤ _
  rw [eq]
  exact (abs_sub_le _ (restricted s x i j) _).trans
    (add_le_add (corr_restricted s hr (NeZero.pos _) hq hd hA z i j hij) le_rfl)

end
end RHM.Correlation
