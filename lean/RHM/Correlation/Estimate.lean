import RHM.Parts.P17S2
import RHM.Correlation.Drift
import RHM.Correlation.Weight
namespace RHM.Correlation
open Finset Parts.P20S2 Codegree
noncomputable section
variable (s : Parameters) [NeZero s.n]
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "J" => Fin (s.r-1)

lemma refresh (b : J) (F : T → ℝ) :
    mean (fun a : T => mean fun u : A => F (Function.update a b u)) = mean F := by
  rw [← pairMean s (fun a u => F (Function.update a b u))]
  have h : mean (fun p : T × A => F (Function.update p.1 b p.2)) =
      mean (fun p : T × A => F p.1) := by
    unfold mean
    exact congrArg (fun z : ℝ => z / Fintype.card (T × A))
      (Equiv.sum_comp (exchange_twice s b).toPerm (fun p => F p.1))
  rw [h,pairMean s (fun a _ => F a)]
  simp only [mean_const]

def sectionAt (x : X) (i : A) (b : J) (a : T) (u : A) :=
  centered s i (Function.update a b u) x

theorem free_estimate (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η R : ℝ} (hη : 0 < η) (hp : η ≤ s.p) (hp' : s.p ≤ 1)
    (hr : 2 ≤ s.r) (hR : 0 ≤ R) (i j : A)
    (dev : ∀ b : J, ∀ a : T, Parts.P23S2.Good {j} a →
      |mean (sectionAt s x j b a)| ≤ R) :
    |H s x i j - (↑(s.r-1) : ℝ)*(1-s.p)*B s x i j| ≤
      (↑(s.r-1) : ℝ) * (Real.sqrt (sqMean (B s x))/η +
        ((s.r-1).factorial:ℝ)/η/s.n + (R +
        ((((s.r-1).choose 2 + (s.r-1) : ℕ) : ℝ) / s.n))) := by
  have hn : 0 < s.n := NeZero.pos _
  unfold H free
  simp only [mul_sum,mean_sum]
  have count (z : ℝ) : (↑(s.r-1):ℝ)*z = ∑ _ : J, z := by simp [nsmul_eq_mul]
  rw [mul_assoc, count, count, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  let f := sectionAt s x i b
  let g := sectionAt s x j b
  have hf : ∀ a u, |f a u| ≤ 1 := fun _ _ => centered_unit s x hp' i _
  have hg : ∀ a u, |g a u| ≤ 1 := fun _ _ => centered_unit s x hp' j _
  have hinc := incoming_collision hn (by omega : 0 < s.r-1) {j} f g hf hg hR (dev b)
  simp only [card_singleton,mul_one] at hinc
  have he := fun a => slice_replace s x hd hq hη hp (f a) (g a) (hf a)
    (by
      intro u v
      unfold g sectionAt
      rw [center_set,center_set]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have hm := (abs_mean_le _).trans ((mean_le_mean he).trans_eq (mean_const _))
  simp only [mean_sub,mean_const_mul] at hm
  have hb : mean (fun a => inner (f a) (g a)) = B s x i j :=
    refresh s b (fun a => centered s i a x * centered s j a x)
  rw [hb] at hm
  rw [← refresh s b (fun a => centered s i a x *
    K s x (fun v => centered s j (Function.update a b v) x) (a b))]
  simp only [Function.update_self,Function.update_idem]
  change |mean (fun a => inner (f a) (K s x (g a))) - _| ≤ _
  have hi := mul_le_of_le_one_left (abs_nonneg (mean (fun a => mean (f a)*mean (g a))))
    (show |1-s.p| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  rw [← abs_mul] at hi
  have hc := collision_ratio_le s hr hn hq hη hp
  rw [abs_le] at hm hi ⊢
  constructor <;> linarith

open P17S1 P17S2 Classical

lemma section_mean (x : X) (hr : 2 ≤ s.r) (j : A) (b : J) (a : T)
    (ha : Parts.P23S2.Good {j} a) :
    ∃ I : Finset A, I.card = s.r-1 ∧ mean (sectionAt s x j b a) = C (s.r-1) I x - s.p := by
  let I := insert j ((univ.image a).erase (a b))
  have hj : j ∉ univ.image a := by
    intro h
    obtain ⟨l,_,e⟩ := mem_image.mp h
    exact ha.2 l (by simp [e])
  have hc : I.card = s.r-1 := by
    unfold I
    rw [card_insert_of_not_mem (fun h => hj (mem_of_mem_erase h)),
      card_erase_of_mem (mem_image_of_mem a (mem_univ b)),
      card_image_of_injective _ ha.1,card_univ,Fintype.card_fin]
    omega
  refine ⟨I,hc,?_⟩
  let F := fun v : A => if insert v I ∈ edgeSets x then (1:ℝ) else 0
  have eq : sectionAt s x j b a = fun v => F v - s.p := by
    funext v
    unfold sectionAt
    rw [center_set,update_image s a ha.1,insert_comm]
  rw [eq,mean_sub,mean_const]
  congr 1
  have hs : ∑ v, F v = ∑ v ∈ univ \ I, F v := by
    symm
    apply sum_subset sdiff_subset
    intro v hv h
    have hvI : v ∈ I := by simpa [hv] using h
    have no : I ∉ edgeSets x := fun he => by
      have := edgeSets_card x _ he
      omega
    simp [F,insert_eq_of_mem hvI,no]
  have hF (v : A) (hv : v ∈ univ \ I) : F v = (edgeCount (edgeSets x) (insert v I) : ℝ) := by
    have c : (insert v I).card = s.r := by
      rw [card_insert_of_not_mem (mem_sdiff.mp hv).2]
      omega
    have h : C s.r (insert v I) x = F v := by
      simpa only [Observables.ind, ← edge_mem] using full s ⟨_,c⟩ x
    rw [← h]
    simp [C,Y]
  unfold mean
  rw [hs,sum_congr rfl hF,← Nat.cast_sum,state_sum_edgeCount_insert,hc,Fintype.card_fin]
  simp [C,Y,show s.r-(s.r-1) = 1 by omega,div_eq_mul_inv,mul_comm]

theorem H_estimate (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η R : ℝ} (hη : 0 < η) (hp : η ≤ s.p) (hp' : s.p ≤ 1)
    (hr : 2 ≤ s.r) (hR : 0 ≤ R) (i j : A)
    (dev : ∀ I : Finset A, I.card = s.r-1 → |C (s.r-1) I x - s.p| ≤ R) :
    |H s x i j - (↑(s.r-1) : ℝ)*(1-s.p)*B s x i j| ≤
      (↑(s.r-1) : ℝ) * (Real.sqrt (sqMean (B s x))/η +
        ((s.r-1).factorial:ℝ)/η/s.n + (R +
        ((((s.r-1).choose 2 + (s.r-1) : ℕ) : ℝ) / s.n))) := by
  apply free_estimate s x hd hq hη hp hp' hr hR i j
  intro b a ha
  obtain ⟨I,hI,e⟩ := section_mean s x hr j b a ha
  rw [e]
  exact dev I hI

def Herror (x : X) (η : ℝ) :=
  (↑(s.r-1) : ℝ) * (Real.sqrt (sqMean (B s x))/η +
    ((s.r-1).factorial:ℝ)/η/s.n + (LowerDegrees.R s (s.r-1) x +
    ((((s.r-1).choose 2 + (s.r-1) : ℕ) : ℝ) / s.n)))

theorem H_concrete (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) (hp' : s.p ≤ 1)
    (hr : 2 ≤ s.r) (i j : A) :
    |H s x i j - (↑(s.r-1) : ℝ)*(1-s.p)*B s x i j| ≤ Herror s x η :=
  H_estimate s x hd hq hη hp hp' hr (LowerDegrees.Rpos s _ x) i j
    (Patterns.code_le s (NeZero.pos _) x)

open P12S1 Seats

theorem drift_concrete {k : ℕ} (hr : 2 ≤ s.r) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) {η : ℝ} (hη : 0 < η)
    (hp : η ≤ s.p) (hp' : s.p ≤ 1)
    (z : SimpleArr s.n s.d k s.r) (i j : A) (hij : i ≠ j) :
    let x := family z.val z.property
    |L (fun y => B s y i j) z / s.N -
      (leftAct (K s x) (B s x) i j + rightAct (K s x) (B s x) i j +
      2*(↑(s.r-1):ℝ)*(1-s.p)*B s x i j)| ≤
      ((s.r:ℝ)*s.r+s.r + 2*cost s.r + 2*penalty s.r)/s.n + 2*Herror s x η := by
  intro x
  have h := drift s hr hq hd hA hp' z i j hij
  dsimp only at h
  have e := H_concrete s x hd hq hη hp hp' hr i j
  rw [abs_le] at e h ⊢
  constructor <;> linarith
end
end RHM.Correlation
