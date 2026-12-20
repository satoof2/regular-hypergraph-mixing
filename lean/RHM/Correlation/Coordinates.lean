import RHM.Correlation.Slice
namespace RHM.Correlation
open Finset Parts.P23S2 Parts.P20S2 Parts.P20S4 Codegree P17S1 P20S1 Classical
noncomputable section
variable (s : Parameters)
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "J" => Fin (s.r-1)

lemma center_set (x : X) (i : A) (a : T) :
    centered s i a x =
    (if insert i (univ.image a) ∈ edgeSets x then 1 else 0) - s.p := by
  unfold centered linkInd
  by_cases h : insert i (univ.image a) ∈ edgeSets x
  · have hc := edgeSets_card x _ h
    have le := card_image_le (s := univ) (f := a)
    rw [card_univ,Fintype.card_fin] at le
    have hp : 0 < s.r := hc ▸ card_pos.mpr ⟨i,mem_insert_self _ _⟩
    have hn : i ∉ univ.image a := by
      intro hi
      rw [insert_eq_of_mem hi] at hc
      omega
    rw [card_insert_of_not_mem hn] at hc
    have ha : Set.InjOn a (↑(univ : Finset J) : Set J) := by
      rw [← card_image_iff,card_univ,Fintype.card_fin]
      omega
    have inj : Function.Injective a := fun _ _ e => ha (mem_univ _) (mem_univ _) e
    simp [inj,hn,h]
  · simp [h]

def free (x : X) (i : A) (a : T) :=
  ∑ b : J, K s x (fun v => centered s i (Function.update a b v) x) (a b)

def coord (x : X) (i : A) (a : T) :=
  K s x (fun v => centered s v a x) i + free s x i a

lemma update_image (a : T) (ha : Function.Injective a) (b : J) (v : A) :
    univ.image (Function.update a b v) = insert v ((univ.image a).erase (a b)) := by
  ext u
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_erase]
  constructor
  · rintro ⟨l,rfl⟩
    by_cases e : l = b
    · left; subst l; exact Function.update_self _ _ _
    · rw [Function.update_of_ne e]
      exact Or.inr ⟨ha.ne e, l,rfl⟩
  · rintro (rfl | ⟨h,l,rfl⟩)
    · exact ⟨b,by simp⟩
    · exact ⟨l,Function.update_of_ne (fun e => h (congrArg a e)) _ _⟩

lemma coord_eq (x : X) (i : A) (a : T) (ha : Function.Injective a)
    (hi : i ∉ univ.image a) : allRows s x i a = coord s x i a := by
  unfold allRows coord free
  dsimp only
  rw [sum_insert hi,sum_image ha.injOn]
  congr 1
  · simp only [K,replaceInd,erase_insert hi,center_set,sub_sub_sub_cancel_right]
  · apply sum_congr rfl
    intro b _
    have h : i ≠ a b := fun e => hi (mem_image.mpr ⟨b,mem_univ _,e.symm⟩)
    have e (v : A) : insert v ((insert i (univ.image a)).erase (a b)) =
        insert i (univ.image (Function.update a b v)) := by
      rw [update_image s a ha,erase_insert_of_ne h,insert_comm]
    simp only [K,replaceInd,e,center_set,sub_sub_sub_cancel_right]

lemma coord_bound [NeZero s.n] (hr : 2 ≤ s.r) (x : X) (hq : 0 < s.q) (i : A) (a : T) :
    |coord s x i a| ≤ s.r := by
  have b (f : A → A) (g : A → T) (u : A) :
      |K s x (fun v => centered s (f v) (g v) x) u| ≤ 1 := by
    have p (v : A) : |w s x u v * (centered s (f u) (g u) x - centered s (f v) (g v) x)| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (state_w_abs_le_one s x hq u v)
      simp only [center_set,sub_sub_sub_cancel_right]
      split_ifs <;> norm_num
    simpa only [mean,K,Fintype.card_fin] using (abs_mean_le _).trans
      ((mean_le_mean p).trans_eq (mean_const _))
  have h := sum_le_sum (s := univ) fun l (_ : l ∈ (univ : Finset J)) =>
    b (fun _ => i) (fun v => Function.update a l v) (a l)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  refine (abs_add_le _ _).trans ((add_le_add (b id (fun _ => a) i)
    ((abs_sum_le_sum_abs _ _).trans h)).trans ?_)
  rw [Nat.cast_sub (by omega : 1 ≤ s.r)]
  norm_num

lemma coord_cost [NeZero s.n] (hr : 2 ≤ s.r) (x : X) (hq : 0 < s.q) (i : A)
    (f : T → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |mean (fun a => f a * (allRows s x i a - coord s x i a))| ≤
      (((s.r-1).choose 2 + (s.r-1) : ℕ):ℝ)*(s.r+s.r:ℝ)/s.n := by
  have b (a : T) : |f a * (allRows s x i a - coord s x i a)| ≤ (s.r:ℝ)+s.r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf a)).trans
      ((abs_sub _ _).trans (add_le_add (allRows_bound s x hq i a hr) (coord_bound s hr x hq i a)))
  have g (a : T) (ha : Good {i} a) : |f a * (allRows s x i a - coord s x i a)| ≤ 0 := by
    have hi : i ∉ univ.image a := by
      intro h
      obtain ⟨l,_,e⟩ := mem_image.mp h
      exact ha.2 l (by simp [e])
    simp [coord_eq s x i a ha.1 hi]
  simpa only [zero_add,card_singleton,mul_one] using
    collisions (NeZero.pos s.n) (by omega : 0 < s.r-1) {i} _ le_rfl (by positivity) g b

end
end RHM.Correlation
