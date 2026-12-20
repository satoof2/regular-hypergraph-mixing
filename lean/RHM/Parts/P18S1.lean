import Mathlib.Algebra.BigOperators.Field
import RHM.Codegree
import Mathlib.Data.Nat.Choose.Bounds

/-! Full links and independent coordinate replacement. Mass is the probability
that an ordered tuple lists a member of a uniform family without repetitions. -/
namespace RHM.Parts.P18S1
open Finset P17S1 P17S2
noncomputable section
variable {n k : ℕ}
abbrev Family (n : ℕ) := Finset (Finset (Fin n))
def link (S : Family n) (i : Fin n) : Family n :=
  univ.filter fun A => i ∉ A ∧ insert i A ∈ S

@[simp] lemma mem_link {S : Family n} {i : Fin n} {A : Finset (Fin n)} :
    A ∈ link S i ↔ i ∉ A ∧ insert i A ∈ S := by simp [link]

lemma link_card (S : Family n) (i : Fin n) :
    (link S i).card = (S.filter fun A => i ∈ A).card := by
  apply card_bij' (fun A _ => insert i A) (fun A _ => A.erase i)
  · intro A h
    exact erase_insert (mem_link.mp h).1
  · intro A h
    exact insert_erase (mem_filter.mp h).2
  · intro A h
    simp [(mem_link.mp h).2]
  · intro A h
    obtain ⟨hS,hi⟩ := mem_filter.mp h
    simp [insert_erase hi,hS]

def Uniform (S : Family n) (k : ℕ) := ∀ A ∈ S, A.card = k
lemma Uniform.linked {S : Family n} (h : Uniform S (k+1)) (i : Fin n) :
    Uniform (link S i) k := by
  intro A hA
  obtain ⟨hi,he⟩ := mem_link.mp hA
  simpa [hi] using h _ he

lemma Uniform.diff {S T : Family n} (h : Uniform S k) : Uniform (S \ T) k :=
  fun A ha => h A (mem_sdiff.mp ha).1

lemma link_diff (S T : Family n) (i : Fin n) :
    link (S \ T) i = link S i \ link T i := by
  ext A
  simp only [mem_link,mem_sdiff]
  tauto

lemma links (S : Family n) (i j : Fin n) : link (link S i) j = link (link S j) i := by
  ext A
  simp only [mem_link,mem_insert,insert_comm i j]
  by_cases h : i = j <;> simp [h, Ne.symm, *]; tauto

def mass (k : ℕ) (S : Family n) : ℝ := (k.factorial : ℝ) * S.card / (n : ℝ)^k

lemma mass_avg {S : Family n} (h : Uniform S (k+1)) :
    mean (fun i => mass k (link S i)) = mass (k+1) S := by
  have e : ∑ i, (link S i).card = (k+1)*S.card := by
    simpa [link_card,edgeCount] using sum_edgeCount_insert h ∅
  simp only [mean,mass,Fintype.card_fin,← sum_div,← mul_sum,← Nat.cast_sum,e,
    Nat.factorial_succ,pow_succ,div_div]
  push_cast
  ring

lemma avg_mono {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_const (hn : 0 < n) (a : ℝ) : mean (fun _ : Fin n => a) = a := by
  simp [mean, mul_div_cancel_left₀,hn.ne']

lemma avg_swap (f : Fin n → Fin n → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

lemma avg_add (f g : Fin n → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by simp [mean,sum_add_distrib,add_div]

lemma avg_mul (a : ℝ) (f : Fin n → ℝ) :
    mean (fun i => a * f i) = a * mean f := by unfold mean; rw [← mul_sum,mul_div_assoc]

lemma mass_le_one (hn : 0 < n) {S : Family n} (h : Uniform S k) : mass k S ≤ 1 := by
  induction k generalizing S with
  | zero =>
    have e : S ⊆ {∅} := fun A ha => mem_singleton.mpr (card_eq_zero.mp (h A ha))
    have t := card_le_card e
    simp at t
    simpa [mass] using t
  | succ k ih =>
    rw [← mass_avg h]
    exact (avg_mono (g := fun _ => 1) fun i => ih (h.linked i)).trans_eq (avg_const hn 1)

lemma mass_sub (k : ℕ) (S T : Family n) :
    mass k S - mass k T ≤ mass k (S \ T) := by
  have h := card_sdiff_add_card_inter S T
  have l := card_le_card (inter_subset_right (s₁ := S) (s₂ := T))
  unfold mass
  rw [← sub_div,← mul_sub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show S.card ≤ (S \ T).card + T.card by omega)

lemma avg_affine (hn : 0 < n) (a b : ℝ) (f : Fin n → ℝ) :
    mean (fun i => a + b * f i) = a + b * mean f := by
  rw [avg_add (fun _ => a) (fun i => b * f i),avg_const hn,avg_mul]

def loss (k : ℕ) (S : Family n) (i j : Fin n) :=
  mass k (link S i \ link S j)

lemma loss_avg {S : Family n} (h : Uniform S (k+2)) (i j : Fin n) :
    mean (fun a => loss k (link S a) i j) = loss (k+1) S i j := by
  unfold loss
  simp_rw [links S _ i,links S _ j,← link_diff]
  exact mass_avg (h.linked i).diff

def boundary (k : ℕ) (S : Family n) := mean fun i => mean (loss k S i)

lemma boundary_avg {S : Family n} (h : Uniform S (k+2)) :
    mean (fun a => boundary k (link S a)) = boundary (k+1) S := by
  unfold boundary
  rw [avg_swap (fun a i => mean (loss k (link S a) i))]
  congr 1
  funext i
  rw [avg_swap (fun a => loss k (link S a) i)]
  exact congrArg mean (funext (loss_avg h i))

/-- Condition on the first coordinate of two independent tuples. -/
lemma step (hn : 0 < n) {S : Family n} (h : Uniform S (k+1)) :
    mass (k+1) S * (1 - mass (k+1) S) ≤
    mean (fun i => mass k (link S i) * (1 - mass k (link S i))) + boundary k S := by
  let f := fun i => mass k (link S i)
  have e (i : Fin n) : f i * (1 - mean f) ≤ f i * (1 - f i) + mean (loss k S i) := by
    have t : mean (fun j => f i + (-f i) * f j) ≤
        mean (fun j => f i * (1 - f i) + 1 * loss k S i j) := by
      apply avg_mono
      intro j
      have a : 0 ≤ f i := by unfold f mass; positivity
      have b : 0 ≤ loss k S i j := by unfold loss mass; positivity
      have c : f i ≤ 1 := mass_le_one hn (h.linked i)
      have d : f i - f j ≤ loss k S i j := mass_sub k _ _
      nlinarith [mul_le_mul_of_nonneg_left d a,mul_le_mul_of_nonneg_right c b]
    rw [avg_affine hn,avg_affine hn] at t
    linarith
  have t := avg_mono e
  simp only [mul_comm (f _) (1 - mean f)] at t
  rw [avg_mul,avg_add (fun i => f i * (1 - f i)) (fun i => mean (loss k S i)),mul_comm] at t
  rw [← mass_avg h]
  exact t

/-- Directed endpoint disagreement is bounded by the sum over coordinate replacements. -/
theorem replacement (hn : 0 < n) {S : Family n} (h : Uniform S (k+1)) :
    mass (k+1) S * (1 - mass (k+1) S) ≤ ((k:ℝ)+1) * boundary k S := by
  induction k generalizing S with
  | zero =>
    have z (i : Fin n) : mass 0 (link S i) * (1 - mass 0 (link S i)) ≤ 0 := by
      by_cases e : (link S i).card = 0
      · simp [mass,e]
      have l : (1:ℝ) ≤ (link S i).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
      simp only [mass,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one]
      nlinarith
    have t := (avg_mono z).trans_eq (avg_const hn 0)
    push_cast
    linarith [step hn h]
  | succ k ih =>
    have t := avg_mono fun i => ih (h.linked i)
    rw [avg_mul,boundary_avg h] at t
    push_cast
    linarith [step hn h]

variable (s : Parameters) (x : State s.n s.r s.d)
def dist (i j : Fin s.n) : ℝ :=
  ((link (edgeSets x) i \ link (edgeSets x) j).card : ℝ) / s.q

lemma dist_symm (i j : Fin s.n) : dist s x i j = dist s x j i := by
  have e := card_sdiff_add_card_inter (link (edgeSets x) i) (link (edgeSets x) j)
  have f := card_sdiff_add_card_inter (link (edgeSets x) j) (link (edgeSets x) i)
  rw [inter_comm] at f
  simp only [link_card,edgeSets_degree] at e f
  unfold dist
  congr 2
  omega

lemma triangle (i j l : Fin s.n) : dist s x i j ≤ dist s x i l + dist s x l j := by
  let L := link (edgeSets x)
  have e : L i \ L j ⊆ (L i \ L l) ∪ (L l \ L j) := by
    intro A ha
    simp only [mem_sdiff,mem_union] at *
    tauto
  unfold dist
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card e).trans (card_union_le _ _)

lemma dist_le (hd : s.d = s.q) (i j : Fin s.n) : dist s x i j ≤ 1 := by
  have e := card_le_card (sdiff_subset (s := link (edgeSets x) i) (t := link (edgeSets x) j))
  rw [link_card,edgeSets_degree] at e
  exact div_le_one_of_le₀ (by exact_mod_cast e.trans_eq hd) (by positivity)

lemma global_row (i : Fin s.n) (hn : 0 < s.n) :
    mean (fun a => mean (dist s x a)) ≤ 2 * mean (dist s x i) := by
  have t (a : Fin s.n) : mean (dist s x a) ≤ dist s x i a + mean (dist s x i) := by
    have u := avg_mono fun b => triangle s x a b i
    rw [avg_add (fun _ => dist s x a i) (dist s x i),avg_const hn,dist_symm s x a i] at u
    exact u
  have u := avg_mono t
  rw [avg_add (dist s x i) (fun _ => mean (dist s x i)),avg_const hn] at u
  linarith

lemma dist_row (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (i : Fin s.n) :
    (1 - s.p) / (2 * s.r) ≤ mean (dist s x i) := by
  have h : Uniform (edgeSets x) (s.r - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s.r)]
    exact edgeSets_card x
  have e : mass (s.r-1+1) (edgeSets x) = s.p := by
    rw [← mass_avg h]
    simp only [mass,link_card,edgeSets_degree,hd]
    exact avg_const hn _
  have hq' : (0:ℝ) < s.q := by exact_mod_cast hq
  have f (a b : Fin s.n) : loss (s.r-1) (edgeSets x) a b = s.p * dist s x a b := by
    unfold loss mass Parameters.p dist
    field_simp; ring
  have g : boundary (s.r-1) (edgeSets x) = s.p * mean (fun a => mean (dist s x a)) := by
    unfold boundary
    have u (a : Fin s.n) : mean (loss (s.r-1) (edgeSets x) a) = s.p * mean (dist s x a) := by
      rw [← avg_mul]
      exact congrArg mean (funext (f a))
    simp_rw [u]
    exact avg_mul _ _
  have t := replacement hn h
  have rr : ((s.r-1:ℕ):ℝ)+1 = s.r := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s.r)
  rw [e,g,rr,mul_left_comm] at t
  have hp : 0 < s.p := by unfold Parameters.p; positivity
  have rpos : (0:ℝ) < s.r := by exact_mod_cast (by omega : 0 < s.r)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_of_mul_le_mul_left t hp,
    mul_le_mul_of_nonneg_left (global_row s x i hn) rpos.le]

def corr (i j : Fin s.n) : ℝ := ((link (link (edgeSets x) i) j).card : ℝ) / s.q

lemma uniform_link (i : Fin s.n) : Uniform (link (edgeSets x) i) (s.r-1) := by
  intro A ha
  obtain ⟨hi,he⟩ := mem_link.mp ha
  have t := edgeSets_card x _ he
  rw [card_insert_of_not_mem hi] at t
  omega

lemma split_dist (i j : Fin s.n) : dist s x i j = Codegree.w s x i j + corr s x i j := by
  let L := link (edgeSets x)
  have h := uniform_link s x i
  have e : ((L i \ L j).filter fun A => j ∈ A) = (L i).filter fun A => j ∈ A := by
    ext A
    simp only [L,mem_filter,mem_sdiff,mem_link]
    tauto
  have f : ((L i \ L j).filter fun A => j ∉ A) = exclusiveLinks (edgeSets x) s.r i j := by
    ext A
    simp only [L,mem_filter,mem_sdiff,mem_link,exclusiveLinks,mem_residuals]
    have t : i ∉ A → insert i A ∈ edgeSets x → A.card = s.r - 1 :=
      fun hi he => h _ (mem_link.mpr ⟨hi,he⟩)
    tauto
  have u := filter_card_add_filter_neg_card_eq_card (s := L i \ L j) (fun A => j ∈ A)
  rw [e,f,add_comm] at u
  unfold dist Codegree.w corr hLink
  rw [link_card,← add_div,← Nat.cast_add,u]

lemma corr_avg (hd : s.d = s.q) (hq : 0 < s.q) (i : Fin s.n) :
    mean (corr s x i) = ((s.r-1:ℕ):ℝ) / s.n := by
  have e : ∑ j, (link (link (edgeSets x) i) j).card = (s.r-1)*s.q := by
    simp only [link_card]
    simpa [edgeCount,link_card,edgeSets_degree,hd] using
      sum_edgeCount_insert (uniform_link s x i) ∅
  simp only [mean,corr,Fintype.card_fin,← sum_div,← Nat.cast_sum,e,Nat.cast_mul]
  rw [mul_div_cancel_right₀ _ (by positivity)]

theorem row_bound (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (i : Fin s.n) :
    (1 - s.p) / (2 * s.r) - ((s.r-1:ℕ):ℝ) / s.n ≤ mean (Codegree.w s x i) := by
  have t := dist_row s x hd hq hr hn i
  rw [show dist s x i = fun j => Codegree.w s x i j + corr s x i j from
    funext (split_dist s x i), avg_add,corr_avg s x hd hq] at t
  linarith

lemma corr_bound (hr : 2 ≤ s.r) (i j : Fin s.n) :
    corr s x i j ≤ (s.n:ℝ)^(s.r-2) / s.q := by
  have h := uniform_link s x i
  rw [show s.r-1 = s.r-2+1 by omega] at h
  have e : link (link (edgeSets x) i) j ⊆ powersetCard (s.r-2) univ :=
    fun A ha => mem_powersetCard.mpr ⟨subset_univ _,h.linked j A ha⟩
  have t := card_le_card e
  rw [card_powersetCard,card_univ,Fintype.card_fin] at t
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast t.trans (Nat.choose_le_pow _ _)

end
end RHM.Parts.P18S1
