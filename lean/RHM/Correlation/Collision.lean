import RHM.Correlation.Base
import RHM.Parts.P23S2

namespace RHM.Correlation
open Finset Parts.P23S2 Parts.P20S2 Parts.P20S4 Codegree P17S1 P20S1
noncomputable section
variable (s : Parameters)
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n

lemma collisions {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (roots : Finset (Fin n)) (f : (Fin m → Fin n) → ℝ)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg : ∀ a, Good roots a → |f a| ≤ c)
    (hb : ∀ a, |f a| ≤ d) :
    |mean f| ≤ c + ((m.choose 2 + m * roots.card : ℕ) : ℝ) * d / n := by
  have t := abs_sum_bad_le roots f hd hb
  simp only [Fintype.card_fin] at t
  let G := univ.filter (Good (ι := Fin m) roots)
  have u : |∑ a ∈ G, f a| ≤ (n:ℝ)^m * c := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a ha =>
      hg a (mem_filter.mp ha).2)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hc
    simpa [Fintype.card_fun] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ G)
  rw [mean,abs_div,abs_of_nonneg (show (0:ℝ) ≤ Fintype.card (Fin m → Fin n) by positivity),
    card_tuples,Fintype.card_fin,sum_eq_good_add_bad roots]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add u t))
    (by positivity)).trans_eq ?_
  rw [show (n:ℝ)^m = (n:ℝ)^(m-1)*n by rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp
  ring

def rowOutside (x : X) (I : Finset A) (i : A) (f : A → ℝ) :=
  (∑ j ∈ univ \ I, w s x i j * (f i - f j)) / s.n

lemma row_collision (x : X) (hq : 0 < s.q) (I : Finset A) (i : A) (hi : i ∈ I)
    (f : A → ℝ) (hf : ∀ j, |f i - f j| ≤ 1) :
    |K s x f i - rowOutside s x I i f| ≤ ((I.card-1 : ℕ):ℝ) / s.n := by
  let g := fun j => w s x i j * (f i - f j)
  have h : (∑ j, g j) - ∑ j ∈ univ \ I, g j = ∑ j ∈ I.erase i, g j := by
    have e := sum_sdiff (f := g) (subset_univ I)
    have u := sum_erase_add _ g hi
    rw [show g i = 0 by simp [g],add_zero] at u
    rw [← e,add_sub_cancel_left]
    exact u.symm
  unfold K rowOutside
  rw [← sub_div,h,abs_div,abs_of_nonneg (show (0:ℝ) ≤ s.n by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (j : A) : |g j| ≤ 1 := by
    unfold g
    rw [abs_mul]
    exact (mul_le_mul (state_w_abs_le_one s x hq i j) (hf j) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  simpa [card_erase_of_mem hi] using sum_le_sum (s := I.erase i) (fun j _ => b j)

def replaceInd (x : X) (I : Finset A) (u v : A) : ℝ :=
  if insert v (I.erase u) ∈ edgeSets x then 1 else 0

def allRows (x : X) (i : A) (a : T) :=
  let I := insert i (univ.image a)
  ∑ u ∈ I, K s x (replaceInd s x I u) u

lemma edge_rows (x : X) (hq : 0 < s.q) (hr : 2 ≤ s.r) (i : A) (a : T)
    (ha : Function.Injective a) (hi : i ∉ univ.image a) :
    |allRows s x i a - exactAction s i a x| ≤
      (s.r:ℝ) * ((s.r-1:ℕ):ℝ) / s.n := by
  let I := insert i (univ.image a)
  have hc : I.card = s.r := by
    unfold I
    rw [card_insert_of_not_mem hi,card_image_of_injective _ ha,card_univ,Fintype.card_fin]
    omega
  have eq (J : Finset A) (hj : J.card = s.r) :
      C s.r J x = if J ∈ edgeSets x then 1 else 0 := by
    simpa only [Observables.ind, ← edge_mem] using full s ⟨J,hj⟩ x
  have e : exactAction s i a x = ∑ u ∈ I, rowOutside s x I u (replaceInd s x I u) := by
    unfold exactAction
    dsimp only
    rw [if_pos ⟨ha,hi⟩]
    apply sum_congr rfl
    intro u hu
    change u ∈ I at hu
    unfold rowOutside
    congr 1
    apply sum_congr rfl
    intro v hv
    have hv' : v ∉ I := (mem_sdiff.mp hv).2
    have hj : (insert v (I.erase u)).card = s.r := by
      rw [card_insert_of_not_mem (fun h => hv' (mem_of_mem_erase h)),card_erase_of_mem hu,hc]
      omega
    unfold replaceInd
    rw [insert_erase hu,eq I hc,eq _ hj]
  rw [e]
  unfold allRows
  dsimp only
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (u : A) (hu : u ∈ I) := row_collision s x hq I u hu (replaceInd s x I u)
    (by intro j; unfold replaceInd; split_ifs <;> norm_num)
  simpa only [sum_const,nsmul_eq_mul,hc,mul_div_assoc] using sum_le_sum b

lemma allRows_bound (x : X) (hq : 0 < s.q) (i : A) (a : T) (hr : 2 ≤ s.r)
    [NeZero s.n] : |allRows s x i a| ≤ s.r := by
  let I := insert i (univ.image a)
  have hc : I.card ≤ s.r := by
    have t := card_insert_le i (univ.image a)
    have h := card_image_le (s := univ) (f := a)
    rw [card_univ,Fintype.card_fin] at h
    unfold I
    omega
  have b (u : A) : |K s x (replaceInd s x I u) u| ≤ 1 := by
    let f := replaceInd s x I u
    have p (v : A) : |w s x u v * (f u - f v)| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (state_w_abs_le_one s x hq u v)
      unfold f replaceInd
      split_ifs <;> norm_num
    simpa only [mean,Fintype.card_fin,K] using
      (abs_mean_le (fun v => w s x u v * (f u - f v))).trans
        ((mean_le_mean p).trans_eq (mean_const _))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s := I) (fun u _ => b u)).trans (by simpa using (Nat.cast_le (α := ℝ)).mpr hc)

lemma change_bound (x : X) (hq : 0 < s.q) (i : A) (a : T) (hr : 2 ≤ s.r)
    [NeZero s.n] : |allRows s x i a - exactAction s i a x| ≤ s.r := by
  by_cases h : Function.Injective a ∧ i ∉ univ.image a
  · have hn : s.r-1 ≤ s.n := by
      simpa using Fintype.card_le_of_injective a h.1
    refine (edge_rows s x hq hr i a h.1 h.2).trans ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos s.n))]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
  · simpa only [exactAction,if_neg h,sub_zero] using allRows_bound s x hq i a hr

def cost (r : ℕ) : ℝ :=
  (r:ℝ)*((r-1:ℕ):ℝ) + (((r-1).choose 2 + (r-1) : ℕ):ℝ)*r

theorem averaged_change [NeZero s.n] (x : X) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (i : A) (f : T → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    |mean (fun a => f a * (allRows s x i a - exactAction s i a x))| ≤ cost s.r / s.n := by
  have b (a : T) : |f a * (allRows s x i a - exactAction s i a x)| ≤
      |allRows s x i a - exactAction s i a x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf a)
  have p (a : T) (ha : Good {i} a) :
      |f a * (allRows s x i a - exactAction s i a x)| ≤
        (s.r:ℝ)*((s.r-1:ℕ):ℝ)/s.n := by
    apply (b a).trans
    apply edge_rows s x hq hr i a ha.1
    rintro h
    obtain ⟨l,_,e⟩ := mem_image.mp h
    exact ha.2 l (by simp [e])
  simpa only [cost,add_div,card_singleton,mul_one] using
    collisions (NeZero.pos s.n) (by omega : 0 < s.r-1) {i}
      (fun a => f a * (allRows s x i a - exactAction s i a x))
      (by positivity : 0 ≤ (s.r:ℝ)*((s.r-1:ℕ):ℝ)/s.n)
      (Nat.cast_nonneg s.r) p (fun a => (b a).trans (change_bound s x hq i a hr))

open Seats P12S1

def expanded (x : X) (i j : A) :=
  mean fun a : T => centered s i a x * allRows s x j a +
    centered s j a x * allRows s x i a

lemma centered_unit (x : X) (hp : s.p ≤ 1) (i : A) (a : T) :
    |centered s i a x| ≤ 1 := by
  have h : 0 ≤ s.p := by unfold Parameters.p; positivity
  unfold centered linkInd
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem corr_expanded [NeZero s.n] {k : ℕ} (hr : 2 ≤ s.r) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) (hp : s.p ≤ 1)
    (z : SimpleArr s.n s.d k s.r) (i j : A) (hij : i ≠ j) :
    |L (fun y => B s y i j) z / s.N - expanded s (family z.val z.property) i j| ≤
      ((s.r:ℝ)*s.r+s.r + 2*cost s.r)/s.n := by
  let x := family z.val z.property
  have b (u v : A) := averaged_change s x hq hr v _ (centered_unit s x hp u)
  have e := corr_restricted s hr (NeZero.pos _) hq hd hA z i j hij
  refine (abs_sub_le _ (restricted s x i j) _).trans ?_
  rw [add_div, two_mul, add_div (cost s.r) (cost s.r)]
  apply add_le_add e
  rw [abs_sub_comm]
  change |expanded s x i j - restricted s x i j| ≤ _
  unfold expanded restricted
  rw [mean_add,mean_add,add_sub_add_comm]
  have h := b i j
  have g := b j i
  simp only [mul_sub,mean_sub] at h g
  exact (abs_add_le _ _).trans (add_le_add h g)

end
end RHM.Correlation
