import RHM.Parts.P23S3
import RHM.Orbit
import RHM.Parts.P25S1
import RHM.Parts.P21S1
import RHM.Parts.P14S4
import RHM.MatrixBounds
import RHM.Parts.SeatGapBounds
import Mathlib.Tactic.FieldSimp

namespace RHM.Parts.P25S2

open Finset RHM.MatrixBounds

/-- The pointwise seat estimate. The coefficient identity is needed only where
both gradients are nonzero. The error matrix can therefore be supported on
exceptional entries in active rows. -/
theorem thirdSeat_abs_le {A B : Type*} [Fintype A] [Fintype B]
    (v : A → B → ℝ) (C D : A → Matrix B B ℝ) (F : Matrix B B ℝ)
    {u K row col : ℝ} (hF : NormBound F K)
    (hcoeff : ∀ a b c, v a b ≠ 0 → v a c ≠ 0 →
      C a b c = u ^ 2 + (F + D a) b c)
    (hunit : ∀ a b c, |D a b c| ≤ 1)
    (hrow : ∀ a b, ((univ.filter fun c => D a b c ≠ 0).card : ℝ) ≤ row)
    (hcol : ∀ a c, ((univ.filter fun b => D a b c ≠ 0).card : ℝ) ≤ col) :
    |(∑ a, bilin (C a) (v a) (v a)) - u ^ 2 * (∑ a, (∑ b, v a b) ^ 2)| ≤
      (K + √(row * col)) * ∑ a, csq (v a) := by
  classical
  have hsplit (a : A) : bilin (C a) (v a) (v a) - u ^ 2 * (∑ b, v a b) ^ 2 =
      bilin (F + D a) (v a) (v a) := by
    have hmain : u ^ 2 * (∑ b, v a b) ^ 2 =
        ∑ b, ∑ c, v a b * u ^ 2 * v a c := by
      rw [pow_two (∑ b, v a b), sum_mul_sum, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by ring
    rw [hmain, bilin, bilin, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases hb : v a b = 0
    · simp [hb]
    by_cases hc : v a c = 0
    · simp [hc]
    rw [hcoeff a b c hb hc]
    ring
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [hsplit]
  have hD : NormBound (D a) (√(row * col)) := by
    simpa only [one_mul] using schur_count (D a) zero_le_one (hunit a) (hrow a) (hcol a)
  exact (hF.add hD).quad_le (v a)

/-- Average the pointwise error and normalize by `NS/2`. Here `W` is the
sum of squared seat gradients and `φ` bounds their weighted mean of `K/N`.
For the exceptional support take `row = 2*r²*q` and `col = N` above, and
`e = √(row*col)` here. -/
theorem upper_of_exception_count {Ω : Type*} [Fintype Ω]
    (μ M Q K W : Ω → ℝ) {N S u φ e : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hμ : ∀ x, 0 ≤ μ x)
    (hpoint : ∀ x, |M x - u ^ 2 * Q x| ≤ (K x + e) * W x)
    (henergy : ∑ x, μ x * W x = 2 * S)
    (hF : ∑ x, μ x * (K x * W x) ≤ 2 * (N * S) * φ) :
    let T := 2 * (∑ x, μ x * M x) / (N * S)
    let Z := 2 * (∑ x, μ x * Q x) / (N * S)
    let b := 4 * (φ + e / N)
    0 ≤ b ∧ T ≤ u ^ 2 * Z + b := by
  dsimp
  have hNS : 0 < N * S := mul_pos hN hS
  have hdiff : (∑ x, μ x * M x) - u ^ 2 * (∑ x, μ x * Q x) =
      ∑ x, μ x * (M x - u ^ 2 * Q x) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have herr : (∑ x, μ x * ((K x + e) * W x)) =
      (∑ x, μ x * (K x * W x)) + e * (2 * S) := by
    rw [← henergy, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have habs : |(∑ x, μ x * M x) - u ^ 2 * (∑ x, μ x * Q x)| ≤
      2 * (N * S) * φ + e * (2 * S) := by
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x, μ x * ((K x + e) * W x) := sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (hμ x)]
        exact mul_le_mul_of_nonneg_left (hpoint x) (hμ x)
      _ ≤ _ := by rw [herr]; linarith
  have hscale : 2 * (2 * (N * S) * φ + e * (2 * S)) / (N * S) =
      4 * (φ + e / N) := by
    field_simp
    ring
  constructor
  · rw [← hscale]
    exact div_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans habs)) hNS.le
  · have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) (show (0 : ℝ) ≤ 2 by norm_num))
      hNS.le
    rw [hscale] at h
    linear_combination h

end RHM.Parts.P25S2

namespace RHM.Parts.P25S2
open P12S1 P12S2 Seats Orbit P25S1 P23S1 Finset Classical MatrixBounds
noncomputable section
variable {n q k r : ℕ} (x : SimpleArr n q k r) (a b c : Seat k r)

private lemma here : label x a ∈ blockVerts x.val a.1 := mem_blockVerts_iff.mpr ⟨_,rfl⟩

def roots := blockVerts x.val a.1 ∪ blockVerts x.val b.1
lemma root_bound : (roots x a b).card ≤ 2*r := by
  simpa [card_blockVerts x.property,two_mul] using
    card_union_le (blockVerts x.val a.1) (blockVerts x.val b.1)

lemma goodSwap (h : good x.val a b c) (i j : Seat k r)
    (hi : i ∈ ({a,b,c} : Finset _)) (hj : j ∈ ({a,b,c} : Finset _)) :
    IsSimple (swapArr s(i,j) x.val) := by
  obtain ⟨U,⟨ha,hb,hc,_⟩,hu⟩ := h
  have sub : ({a,b,c} : Finset _) ⊆ U.val := by simp [insert_subset_iff,ha,hb,hc]
  have get (z) (hz : z ∈ ({a,b,c} : Finset _)) :
      ∃ l, tripleEmbedding U l = z := by
    have hm := sub hz
    rw [← tripleEmbedding_range] at hm
    simpa using hm
  obtain ⟨l,rfl⟩ := get i hi
  obtain ⟨m,rfl⟩ := get j hj
  rw [← arrangementAction_swap]
  exact hu _

lemma freeSwap (hr : 2 ≤ r) (d : Disjoint (blockVerts x.val a.1) (blockVerts x.val b.1))
    (h : IsSimple (swapArr s(a,b) x.val)) : Free x a b := by
  have out := disjoint_left.mp d.symm (here x b)
  have ne : a.1 ≠ b.1 := fun e => out (e.symm ▸ here x b)
  refine ⟨out,?_⟩
  intro hm
  obtain ⟨e,he,eq⟩ := mem_map.mp hm
  obtain ⟨i,rfl⟩ := mem_family_iff.mp he
  change blockVerts x.val i = insert (label x b) (residual x a) at eq
  by_cases ia : i = a.1
  · subst i
    exact out (eq.symm ▸ mem_insert_self _ _)
  by_cases ib : i = b.1
  · subst i
    have pos : 0 < (residual x a).card := by
      rw [P23S1.residual,card_erase_of_mem (here x a),card_blockVerts x.property]
      omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact disjoint_left.mp d (mem_of_mem_erase hv) (by rw [eq]; exact mem_insert_of_mem hv)
  exact ia (h.2 ((moved_other x a b i ia ib).trans (eq.trans (moved_first x a b ne).symm)))

lemma good_of_free (ha : Active s(a,b) x)
    (ac : Free x a c) (bc : Free x b c) (ca : Free x c a) (cb : Free x c b) :
    good x.val a b c := by
  have ab := activeFree x a b ha
  have ba := activeFree x b a (by rw [Sym2.eq_swap]; exact ha)
  have ne (i j) (h : Free x i j) : i ≠ j := fun e => h.1 (e ▸ here x i)
  have e := ne a b ab
  have f := ne a c ac
  have g := ne b c bc
  let U : SeatTriple k r := ⟨{a,b,c},by simp [e,f,g]⟩
  refine ⟨U,⟨by simp [U],by simp [U],by simp [U],e,f,g⟩,?_⟩
  intro σ
  change IsSimple (x.val.trans (seatPermutation (tripleEmbedding U) σ⁻¹))
  rw [map_inv]
  apply simplePerm x {a,b,c}
  · intro i hi j hj hij
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact False.elim (hij rfl) | assumption
  intro i hi
  apply Equiv.Perm.viaEmbedding_apply_of_not_mem
  rintro ⟨j,rfl⟩
  apply hi
  change tripleEmbedding U j ∈ U.val
  rw [← tripleEmbedding_range]
  exact mem_image_of_mem _ (mem_univ _)

lemma four (hr : 2 ≤ r) (ha : Active s(a,b) x)
    (d : Disjoint (roots x a b) (blockVerts x.val c.1)) :
    good x.val a b c ↔ Free x a c ∧ Free x b c ∧ Free x c a ∧ Free x c b := by
  obtain ⟨da,db⟩ := disjoint_union_left.mp d
  constructor
  · intro h
    have u := goodSwap x a b c h
    exact ⟨freeSwap x a c hr da (u _ _ (by simp) (by simp)),
      freeSwap x b c hr db (u _ _ (by simp) (by simp)),
      freeSwap x c a hr da.symm (u _ _ (by simp) (by simp)),
      freeSwap x c b hr db.symm (u _ _ (by simp) (by simp))⟩
  rintro ⟨ac,bc,ca,cb⟩
  exact good_of_free x a b c ha ac bc ca cb


def coeff (a : Seat k r) : Matrix (Seat k r) (Seat k r) ℝ :=
  fun b c => if good x.val a b c then 1 else 0

def base (p : ℝ) := Fmat (edges x) p (label x) (P23S1.residual x)

def err (p : ℝ) (a : Seat k r) : Matrix (Seat k r) (Seat k r) ℝ :=
  fun b c => if Active s(a,b) x ∧ Active s(a,c) x then
    coeff x a b c - ((1-p)^2 + base x p b c) else 0

lemma vacancy (d : Disjoint (blockVerts x.val a.1) (blockVerts x.val b.1)) :
    1 - ind (edges x) (P23S1.residual x a) (label x b) =
      if Free x a b then (1:ℝ) else 0 := by
  have h := disjoint_left.mp d.symm (here x b)
  have g : label x b ∉ P23S1.residual x a := fun m => h (mem_of_mem_erase m)
  simp [ind,Free,h,g]
  split <;> simp_all

lemma support (hr : 2 ≤ r) (p : ℝ) :
    (univ.filter fun c => err x p a b c ≠ 0) ⊆ touching x (roots x a b) := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun d => (mem_filter.mp hi).2 ?_⟩
  unfold err
  split
  · rename_i h
    have ac := activeFree x a i h.2
    have ca := activeFree x i a (by rw [Sym2.eq_swap]; exact h.2)
    have db := (disjoint_union_left.mp d).2
    unfold base Fmat coeff
    rw [vacancy x b i db,vacancy x i b db.symm]
    simp only [four x a b i hr h.1 d,ac,ca,true_and]
    by_cases u : Free x b i <;> by_cases v : Free x i b <;> simp [u,v]
  · rfl

lemma unitErr (p : ℝ) : |err x p a b c| ≤ 1 := by
  unfold err
  split
  · unfold coeff base Fmat ind
    split_ifs <;> ring_nf <;> norm_num
  · simp

lemma point (hr : 2 ≤ r) (p : ℝ) (f : State n r q → ℝ) {K : ℝ}
    (hf : NormBound (base x p) K) :
    |(∑ i, ∑ j, ∑ l, if good x.val i j l then u f x i j * u f x i l else 0) -
      (1-p)^2 * (∑ i, z f x i ^ 2)| ≤
      (K + √(2*(r:ℝ)^2*q*(n*q))) * ∑ i, csq (u f x i) := by
  have actv (i j) (h : u f x i j ≠ 0) : Active s(i,j) x :=
    Classical.byContradiction fun e => h (P14S4.inactive_zero f x _ e)
  have h := thirdSeat_abs_le (u f x) (coeff x) (err x p) (base x p)
    (u := 1-p) (row := 2*(r:ℝ)^2*q) (col := (n:ℝ)*q) hf
    (fun i j l hj hl => by
      simp only [Matrix.add_apply,err,actv i j hj,actv i l hl,and_self,if_true]; ring)
    (fun i j l => unitErr x i j l p)
    (fun i j => by
      have z := (card_le_card (support x i j hr p)).trans
        ((touching_le x _).trans (Nat.mul_le_mul_right _ (root_bound x i j)))
      have w : (2*r)*(q*r) = 2*r^2*q := by ring
      rw [w] at z
      exact_mod_cast z)
    (fun i l => by
      have w : (univ : Finset (Seat k r)).card = n*q := by
        rw [card_univ, ← Fintype.card_congr x.val]; simp [Token]
      exact_mod_cast (card_filter_le univ (fun j => err x p i j l ≠ 0)).trans w.le)
  simpa [bilin,coeff,z,mul_ite,ite_mul] using h


def fullSeats := univ.filter fun c => good x.val a b c
def farSeats := univ.filter fun c => good x.val a b c ∧
  Disjoint (roots x a b) (blockVerts x.val c.1)

lemma pair_inside (U : SeatTriple k r) (ha : a ∈ U.val) (hb : b ∈ U.val) (ne : a ≠ b) :
    s(a,b) ∈ threePairs (tripleEmbedding U) := by
  rw [← tripleEmbedding_range] at ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [threePairs,P24S1.transp,seatMove,Sym2.eq_iff] at ne ⊢

lemma full_le :
    (fullSeats x a b).card ≤ completeThirdSeatCount x.val s(a,b) := by
  have witness (i) (h : i ∈ fullSeats x a b) :
      ∃ U : SeatTriple k r, covers U a b i ∧ completeArrangement (tripleEmbedding U) x.val :=
    (mem_filter.mp h).2
  unfold completeThirdSeatCount incidenceCount
  refine card_le_card_of_injective (f := fun i => ⟨(witness i.val i.property).choose,?_⟩) ?_
  · obtain ⟨i,hi⟩ := i
    obtain ⟨⟨ha,hb,_,ab,_⟩,hc⟩ := (witness i hi).choose_spec
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨hc,pair_inside a b _ ha hb ab⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩ h
  apply Subtype.ext
  have he : (witness i hi).choose = (witness j hj).choose := congrArg Subtype.val h
  have eq (l) (hl : l ∈ fullSeats x a b) : (witness l hl).choose.val = {a,b,l} := by
    obtain ⟨⟨ha,hb,hc,ab,ac,bc⟩,_⟩ := (witness l hl).choose_spec
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,ha,hb,hc])
    rw [(witness l hl).choose.property]
    simp [ab,ac,bc]
  have hm : i ∈ ({a,b,j} : Finset _) := by rw [← eq j hj,← he,eq i hi]; simp
  obtain ⟨⟨_,_,_,_,ai,bi⟩,_⟩ := (witness i hi).choose_spec
  simpa [Ne.symm ai,Ne.symm bi] using hm


/-- The mandatory third input is already present in the seat enumeration.
Each ordering of its residual gives the same four tests. -/
def tupleTest (v : Fin n) (R : Finset (Fin n)) : Fin 5 → ℝ :=
  ![1,ind (edges x) (P23S1.residual x a) v,
    ind (edges x) (P23S1.residual x b) v,
    ind (edges x) R (label x a),
    ind (edges x) R (label x b)]

def test (i : Seat k r) := tupleTest x a b (label x i) (P23S1.residual x i)

def holes : Finset (Fin 5) := {1,2,3,4}
def far := univ.filter fun i : Seat k r =>
  Disjoint (roots x a b) (blockVerts x.val i.1)

def Patterns (p ε : ℝ) := ∀ D ⊆ holes,
  |(∑ i ∈ far x a b, (p / ((n:ℝ)*q)) * ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D,
    test x a b i j) - p ^ (({0} : Finset (Fin 5)) ∪ D).card| ≤ ε

lemma mixed (hr : 2 ≤ r) (ha : Active s(a,b) x) {p ε : ℝ} (hp : Patterns x a b p ε) :
    |p*((farSeats x a b).card / ((n:ℝ)*q)) - p*(1-p)^4| ≤ 16*ε := by
  have z := P21S1.abs_weighted_present_absent_sub_le_of_forall
    (far x a b) (fun _ => p / ((n:ℝ)*q)) (test x a b)
    (P := {0}) (A := holes) (by decide) p ε hp
  have h (i) (hi : i ∈ far x a b) :
      (∏ j ∈ ({0} : Finset (Fin 5)), test x a b i j) *
        (∏ j ∈ holes, (1-test x a b i j)) = if good x.val a b i then 1 else 0 := by
    have d := (mem_filter.mp hi).2
    obtain ⟨da,db⟩ := disjoint_union_left.mp d
    rw [prod_singleton,holes,prod_insert (by decide),prod_insert (by decide),
      prod_insert (by decide),prod_singleton]
    change 1 * ((1 - ind (edges x) (P23S1.residual x a) (label x i)) *
      ((1 - ind (edges x) (P23S1.residual x b) (label x i)) *
      ((1 - ind (edges x) (P23S1.residual x i) (label x a)) *
       (1 - ind (edges x) (P23S1.residual x i) (label x b))))) = _
    rw [vacancy x a i da,vacancy x b i db,vacancy x i a da.symm,vacancy x i b db.symm]
    simp only [four x a b i hr ha d]
    split_ifs <;> first | norm_num <;> done | tauto
  have eq : (far x a b).filter (good x.val a b) = farSeats x a b := by
    ext; simp [far,farSeats,and_comm]
  rw [sum_congr rfl (fun i hi => congrArg (fun v => p / ((n:ℝ)*q) * v) (h i hi))] at z
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,eq,sum_const,nsmul_eq_mul,
    card_singleton,pow_one,show holes.card = 4 by decide] at z
  rw [show p*((farSeats x a b).card / ((n:ℝ)*q)) =
      (farSeats x a b).card * (p / ((n:ℝ)*q)) by ring]
  norm_num at z
  exact z

lemma interiorRate (hr : 2 ≤ r) (ha : Active s(a,b) x)
    (hn : 0 < n) (hq : 0 < q) {p ε : ℝ} (hp : 0 < p) (h : Patterns x a b p ε) :
    |(fullSeats x a b).card / ((n:ℝ)*q) - (1-p)^4| ≤
      16*ε/p + 2*(r:ℝ)^2/n := by
  have he := mixed x a b hr ha h
  rw [← mul_sub,abs_mul,abs_of_pos hp] at he
  have hd := (le_div_iff₀ hp).mpr ((mul_comm _ p).le.trans he)
  have hN : 0 < (n:ℝ)*q := by positivity
  have sub : farSeats x a b ⊆ fullSeats x a b := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have cov : fullSeats x a b ⊆ farSeats x a b ∪ touching x (roots x a b) := by
    intro i hi
    have g := (mem_filter.mp hi).2
    simp [farSeats,touching,g,Classical.em]
  have hcard := (card_le_card cov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((touching_le x _).trans
      (Nat.mul_le_mul_right _ (root_bound x a b))) _))
  have hgap := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) hN.le
  push_cast at hgap
  rw [add_div,show 2*(r:ℝ)*(q*r)/((n:ℝ)*q) = 2*(r:ℝ)^2/n by field_simp; ring] at hgap
  have hl := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)) hN.le
  obtain ⟨l,u⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith [show 0 ≤ 2*(r:ℝ)^2/n by positivity],by linarith⟩


variable (f : State n r q → ℝ)

def cost (H : SimpleArr n q k r → ℝ) :=
  mean fun y => H y * ∑ t, gradient f t y ^ 2

lemma lower (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q) {p : ℝ} (hp : 0 < p)
    (ε : SimpleArr n q k r → ℝ)
    (h : ∀ y a b, Active s(a,b) y → Patterns y a b p (ε y)) :
    (n:ℝ)*q * ((1-p)^4 * S (k := k) f -
      cost f (fun y => 16*ε y/p + 2*(r:ℝ)^2/n)) ≤ 2*T₆ (k := k) f := by
  refine le_trans ?_ (show _ ≤ 2*T₆ (k := k) f from
    (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp (T₆_lower (k := k) f))
  unfold S cost mean
  rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro t _
  by_cases ht : Active t y
  · induction t using Sym2.ind with
    | _ i j =>
      have l := (abs_le.mp (interiorRate y i j hr ht hn hq hp (h y i j ht))).1
      have z := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*q)).mp
        (show (1-p)^4 - (16*ε y/p + 2*(r:ℝ)^2/n) ≤
          (fullSeats y i j).card / ((n:ℝ)*q) by linarith)
      have m := z.trans (Nat.cast_le.mpr (full_le y i j))
      convert mul_le_mul_of_nonneg_left m (sq_nonneg (gradient f s(i,j) y)) using 1
      ring
  · simp [P14S4.inactive_zero f y t ht]

lemma upper (hr : 2 ≤ r) (p : ℝ) (K : SimpleArr n q k r → ℝ)
    (h : ∀ y, NormBound (base y p) (K y)) :
    T₆ (k := k) f ≤ (1-p)^2 * Z₀ (k := k) f +
      2 * cost f (fun y => K y + √(2*(r:ℝ)^2*q*(n*q))) := by
  unfold T₆ Z₀ cost mean
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have e := (abs_le.mp (point y hr p f (h y))).2
  simp only [csq,cdot,← sq,P14S4.orientedSquares] at e
  rw [mul_left_comm (K y + _) 2] at e
  exact sub_le_iff_le_add'.mp e

lemma cost_nonneg {H : SimpleArr n q k r → ℝ} (h : ∀ y, 0 ≤ H y) :
    0 ≤ cost f H := by
  unfold cost mean
  exact div_nonneg (sum_nonneg fun y _ => mul_nonneg (h y)
    (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

theorem interiorSeat (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1/2) (hs : 0 < S (k := k) f)
    (ε K : SimpleArr n q k r → ℝ) (he : ∀ y, 0 ≤ ε y) (hk : ∀ y, 0 ≤ K y)
    (h : ∀ y a b, Active s(a,b) y → Patterns y a b p (ε y))
    (hf : ∀ y, NormBound (base y p) (K y)) :
    (1-p)^2 - 4 * (cost f (fun y => 16*ε y/p + 2*(r:ℝ)^2/n) / S (k := k) f +
      4 * cost f (fun y => K y + √(2*(r:ℝ)^2*q*(n*q))) / ((n:ℝ)*q*S (k := k) f)) ≤
      2*Z₀ (k := k) f / ((n:ℝ)*q*S (k := k) f) := by
  have hnq : 0 < (n:ℝ)*q*S (k := k) f := by positivity
  apply RHM.seat_lower_of_two_counts (T := 2*T₆ (k := k) f / ((n:ℝ)*q*S (k := k) f))
  · linarith
  · exact div_nonneg (cost_nonneg f fun y => by have := he y; positivity) hs.le
  · exact div_nonneg (mul_nonneg (by norm_num)
      (cost_nonneg f fun y => by have := hk y; positivity)) hnq.le
  · apply (le_div_iff₀ hnq).mpr
    refine le_trans (le_of_eq ?_) (lower f hr hn hq hp ε h)
    field_simp
    ring
  · rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ hnq.le
    linarith only [upper f hr p K hf]

/-- Injective average, summing only the tuples whose mandatory edge is present.
The first coordinate specifies the seat and the others order its residual. -/
def orderedAverage (D : Finset (Fin 5)) : ℝ :=
  (∑ i ∈ far x a b, ∑ _e : Fin (r-1) ≃ P23S1.residual x i,
    ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D, test x a b i j) /
    ((n-(roots x a b).card).descFactorial r : ℝ)

def OrderedPatterns (p δ : ℝ) := ∀ D ⊆ holes,
  |orderedAverage x a b D - p ^ (({0} : Finset (Fin 5)) ∪ D).card| ≤ δ

def correction (n r : ℕ) : ℝ := ((r.choose 2 + r*(2*r) : ℕ) : ℝ) / n

lemma fraction (hr : 2 ≤ r) (hn : 0 < n) :
    let c := ((n-(roots x a b).card).descFactorial r : ℝ) / (n:ℝ)^r
    0 ≤ c ∧ c ≤ 1 ∧ 1-c ≤ correction n r := by
  have e := P23S2.real_pow_sub_descFactorial (ι := Fin r) (roots x a b)
  simp only [Fintype.card_fin] at e
  have hn' : 0 < (n:ℝ)^r := by positivity
  refine ⟨by positivity, (div_le_iff₀ hn').mpr (by rw [one_mul]; exact sub_nonneg.mp e.1), ?_⟩
  dsimp
  rw [← div_self hn'.ne']
  unfold correction
  have m := Nat.add_le_add_left (Nat.mul_le_mul_left r (root_bound x a b)) (r.choose 2)
  have l := e.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m) (by positivity))
  rw [← sub_div]
  apply (div_le_iff₀ hn').mpr
  refine l.trans (le_of_eq ?_)
  conv => rhs; arg 2; rw [show r = r-1+1 by omega,pow_succ]
  field_simp
  ring

lemma ordered_to_patterns (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q) (hnr : 3*r ≤ n)
    {p δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hd : p = ((r-1).factorial : ℝ)*q/(n:ℝ)^(r-1))
    (h : OrderedPatterns x a b p δ) :
    Patterns x a b p (δ + correction n r) := by
  intro D hD
  let c := ((n-(roots x a b).card).descFactorial r : ℝ) / (n:ℝ)^r
  have hc : 0 < ((n-(roots x a b).card).descFactorial r : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hle : r ≤ n-(roots x a b).card := by have := root_bound x a b; omega
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos r) (Nat.choose_pos hle)
  have he (i : Seat k r) : Fintype.card (Fin (r-1) ≃ P23S1.residual x i) =
      (r-1).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [(labeled_seating x).card_Q])),
      Fintype.card_fin]
  have eq : (∑ i ∈ far x a b, p / ((n:ℝ)*q) *
      ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D, test x a b i j) = c * orderedAverage x a b D := by
    unfold orderedAverage
    simp only [sum_const,card_univ,he,nsmul_eq_mul,← mul_sum]
    dsimp [c]
    rw [hd,show (n:ℝ)^r = (n:ℝ)^(r-1)*n by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  rw [eq]
  obtain ⟨hl,hu,hm⟩ := fraction x a b hr hn
  let v := p ^ (({0} : Finset (Fin 5)) ∪ D).card
  change |c * orderedAverage x a b D - v| ≤ _
  rw [show c * orderedAverage x a b D - v =
    c * (orderedAverage x a b D - v) - (1-c)*v by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h D hD)
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (show 0 ≤ v by unfold v; positivity)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hu) (pow_le_one₀ hp.le hp1)).trans hm


/-- Interface for a normalized fourth-trace estimate from 23. -/
def traceScale (n q : ℕ) (t : ℝ) := √(√(t*((n:ℝ)*q)^4))

lemma base_norm {p t : ℝ} (hn : 0 < n) (hq : 0 < q)
    (h : |traceFour (base x p) / ((n:ℝ)*q)^4| ≤ t) :
    NormBound (base x p) (traceScale n q t) := by
  have hs : IsSymm (base x p) := Fmat_symm p
  exact (normBound_traceFour _ hs).mono (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    ((div_le_iff₀ (by positivity : 0 < ((n:ℝ)*q)^4)).mp (abs_le.mp h).2)))

theorem orderedSeat (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q) (hnr : 3*r ≤ n)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hd : p = ((r-1).factorial : ℝ)*q/(n:ℝ)^(r-1)) (hs : 0 < S (k := k) f)
    (δ t : SimpleArr n q k r → ℝ) (hδ : ∀ y, 0 ≤ δ y)
    (h : ∀ y a b, Active s(a,b) y → OrderedPatterns y a b p (δ y))
    (ht : ∀ y, |traceFour (base y p) / ((n:ℝ)*q)^4| ≤ t y) :
    (1-p)^2 - 4 * (cost f (fun y => 16*(δ y + correction n r)/p + 2*(r:ℝ)^2/n) /
      S (k := k) f + 4 * cost f (fun y => traceScale n q (t y) + √(2*(r:ℝ)^2*q*(n*q))) /
      ((n:ℝ)*q*S (k := k) f)) ≤ 2*Z₀ (k := k) f / ((n:ℝ)*q*S (k := k) f) := by
  exact interiorSeat f hr hn hq hp hp' hs (fun y => δ y + correction n r)
    (fun y => traceScale n q (t y))
    (fun y => add_nonneg (hδ y) (by unfold correction; positivity))
    (fun _ => Real.sqrt_nonneg _)
    (fun y i j ha => ordered_to_patterns y i j hr hn hq hnr hp (by linarith) hd (h y i j ha))
    (fun y => base_norm y hn hq (ht y))

variable {m : ℕ}

def seatError (g : State n (m+1) q → ℝ) (p : ℝ)
    (δ ε : SimpleArr n q k (m+1) → ℝ) :=
  4 * (cost g (fun y => 16*(δ y + correction n (m+1))/p + 2*((m:ℝ)+1)^2/n) /
    S (k := k) g + 4 * cost g (fun y =>
      traceScale n q (P23S3.cost n (m+1) 0 p (256*ε y)) +
      √(2*((m:ℝ)+1)^2*q*(n*q))) / ((n:ℝ)*q*S (k := k) g))

/-- The two seat premises of P26S3.normalized_lower, without a J restriction. -/
theorem seat_of_patterns (g : State n (m+1) q → ℝ)
    (hr : 2 ≤ m+1) (hn : 0 < n) (hq : 0 < q) (hnr : 3*(m+1) ≤ n)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hd : p = (m.factorial : ℝ)*q/(n:ℝ)^m) (hs : 0 < S (k := k) g)
    (δ ε : SimpleArr n q k (m+1) → ℝ) (hδ : ∀ y, 0 ≤ δ y) (he : ∀ y, 0 ≤ ε y)
    (h : ∀ y a b, Active s(a,b) y → OrderedPatterns y a b p (δ y))
    (hf : ∀ y, P23S3.FError y p (ε y)) :
    0 ≤ seatError g p δ ε ∧
    (1-p)^2 - seatError g p δ ε ≤ 2*Z₀ (k := k) g / ((n:ℝ)*q*S (k := k) g) := by
  unfold seatError
  constructor
  · apply mul_nonneg (by norm_num)
    apply add_nonneg
    · exact div_nonneg (cost_nonneg g fun y => by
        have := hδ y
        unfold correction
        positivity) hs.le
    · exact div_nonneg (mul_nonneg (by norm_num) (cost_nonneg g fun y => by
        unfold traceScale
        positivity)) (by positivity)
  · have ht (y : SimpleArr n q k (m+1)) :=
      P23S3.trace_F y (q := (q:ℝ)) hn (by positivity) rfl hd (by linarith) (he y) (hf y)
    simpa only [Nat.cast_add,Nat.cast_one] using
      orderedSeat g hr hn hq hnr hp hp' hd hs δ
        (fun y => P23S3.cost n (m+1) 0 p (256*ε y)) hδ h ht

def mass (y : SimpleArr n q k r) :=
  (∑ t, gradient f t y ^ 2) / Fintype.card (SimpleArr n q k r) / S (k := k) f

lemma mass_eq (H : SimpleArr n q k r → ℝ) :
    ∑ y, mass f y * H y = cost f H / S (k := k) f := by
  simp only [mass,cost,mean,div_mul_eq_mul_div,← sum_div]
  simp_rw [mul_comm (H _)]

lemma mass_star (hs : 0 < S (k := k) f) (H : SimpleArr n q k r → ℝ) :
    ∑ y, mass f y * H y = E_star f hs (fun y _ => H y) := by
  rw [mass_eq]
  simp only [cost,E_star,← sum_mul,mul_comm (H _)]

lemma mass_one (hs : 0 < S (k := k) f) :
    ∑ y : SimpleArr n q k r, mass f y = 1 := by
  simpa [cost,S] using (mass_eq f (fun _ : SimpleArr n q k r => 1)).trans
    (show cost f (fun _ : SimpleArr n q k r => 1) / S (k := k) f = 1 by
      simpa [cost,S] using div_self hs.ne')

def budget (n r : ℕ) (η d e : ℝ) :=
  4 * (16*(d + correction n r)/η + 2*(r:ℝ)^2/n +
    4 * (√(√(P23S3.cost n r 0 η (256*e))) + √(2*(r:ℝ)^2/n)))

lemma scale_eq (hn : 0 < n) (hq : 0 < q) (t : ℝ) :
    traceScale n q t + √(2*(r:ℝ)^2*q*(n*q)) =
      (n:ℝ)*q * (√(√t) + √(2*(r:ℝ)^2/n)) := by
  have hN : 0 < (n:ℝ)*q := by positivity
  unfold traceScale
  rw [mul_add,show ((n:ℝ)*q)^4 = (((n:ℝ)*q)^2)^2 by ring,
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq hN.le,mul_comm (√(√t)),
    show 2*(r:ℝ)^2*q*(n*q) = ((n:ℝ)*q)^2 * (2*(r:ℝ)^2/n) by field_simp; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le]


lemma trace_avg {α : Type*} [Fintype α] (w E : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (he : ∀ i, 0 ≤ E i)
    {p η e : ℝ} (hη : 0 < η) (hp : η ≤ p) (h : ∑ i, w i * E i ≤ e) :
    ∑ i, w i * √(√(P23S3.cost n r 0 p (256*E i))) ≤
      √(√(P23S3.cost n r 0 η (256*e))) := by
  have hp0 := hη.trans_le hp
  refine (weighted_fourth_root_le univ w (fun i => P23S3.cost n r 0 p (256*E i))
    (fun i _ => hw i) hw1 (fun i _ => by have := he i; unfold P23S3.cost; positivity)).trans ?_
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  unfold P23S3.cost
  simp only [mul_add,sum_add_distrib,← sum_mul,hw1,one_mul]
  have hh := pow_le_pow_left₀ hη.le hp 4
  apply add_le_add
  · simp_rw [mul_left_comm (w _) ((p^4)⁻¹),mul_left_comm (w _) 256,← mul_sum]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hh) (mul_le_mul_of_nonneg_left h (by norm_num))
      (mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hw i) (he i))) (by positivity)
  · by_cases hn : n = 0
    · simp [hn]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hh (by positivity))


theorem seatError_le (g : State n (m+1) q → ℝ) (hn : 0 < n) (hq : 0 < q)
    (hs : 0 < S (k := k) g) {η p d e : ℝ} (hη : 0 < η) (hp : η ≤ p)
    (δ ε : SimpleArr n q k (m+1) → ℝ) (hδ : ∀ y, 0 ≤ δ y) (he : ∀ y, 0 ≤ ε y)
    (hd : E_star g hs (fun y _ => δ y) ≤ d) (hf : E_star g hs (fun y _ => ε y) ≤ e) :
    seatError g p δ ε ≤ budget n (m+1) η d e := by
  rw [← mass_star g hs δ] at hd
  rw [← mass_star g hs ε] at hf
  have hw (i : SimpleArr n q k (m+1)) : 0 ≤ mass g i := by
    unfold mass
    exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hs.le
  have hw1 := mass_one g hs
  have ht := trace_avg (n := n) (r := m+1) (mass g) ε hw hw1 he hη hp hf
  unfold seatError budget
  rw [Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · rw [← mass_eq]
    simp_rw [mul_add (mass g _), ← mul_div_assoc, mul_left_comm (mass g _) 16,
      mul_add (mass g _)]
    simp only [sum_add_distrib,← sum_div,← mul_sum,← sum_mul,hw1,one_mul]
    have hd0 := (sum_nonneg (s := univ) fun i _ => mul_nonneg (hw i) (hδ i)).trans hd
    apply add_le_add_right
    exact div_le_div₀ (by unfold correction; positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_right hd _) (by norm_num)) hη hp
  · rw [mul_div_assoc, mul_comm ((n:ℝ)*q) (S (k := k) g), ← div_div, ← mass_eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)*q)).mpr
    have hscale := scale_eq (r := m+1) hn hq
    rw [Nat.cast_add,Nat.cast_one] at hscale
    simp_rw [hscale,mul_left_comm (mass g _) ((n:ℝ)*q),← mul_sum]
    rw [mul_comm _ ((n:ℝ)*q)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [mul_add,sum_add_distrib,← sum_mul,hw1,one_mul]
    exact add_le_add_right ht _


open Filter

theorem budget_tendsto (r : ℕ) (η : ℝ) (d e : ℕ → ℝ)
    (hd : Tendsto d atTop (nhds 0)) (he : Tendsto e atTop (nhds 0)) :
    Tendsto (fun n => budget n r η (d n) (e n)) atTop (nhds 0) := by
  have small (C : ℝ) : Tendsto (fun n : ℕ => C / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => correction n r) atTop (nhds 0) := small _
  have ht : Tendsto (fun n => P23S3.cost n r 0 η (256*e n)) atTop (nhds 0) := by
    unfold P23S3.cost
    simp_rw [← div_div]
    simpa using (((he.const_mul 256).const_mul ((η^4)⁻¹)).add
      ((small (((4*r).choose 2 + 4*r*0 : ℕ) : ℝ)).div_const (η^4)))
  have hs := small (2*(r:ℝ)^2)
  simpa only [budget,zero_add,zero_div,mul_zero,Real.sqrt_zero] using
    (((((hd.add hc).const_mul 16).div_const η).add hs).add
      ((ht.sqrt.sqrt.add hs.sqrt).const_mul 4)).const_mul 4


/-- A common error for all functions in the small-J branch.
Only the two weighted pattern estimates use the J hypothesis. -/
theorem uniformSeat (g : State n (m+1) q → ℝ)
    (hr : 2 ≤ m+1) (hn : 0 < n) (hq : 0 < q) (hnr : 3*(m+1) ≤ n)
    (hN : 0 < (n:ℝ)*q) (hs : 0 < S (k := k) g)
    {η p d e : ℝ} (hη : 0 < η) (hp : η ≤ p) (hp' : p ≤ 1/2)
    (hd0 : 0 ≤ d) (hd : p = (m.factorial : ℝ)*q/(n:ℝ)^m)
    (δ ε : SimpleArr n q k (m+1) → ℝ) (hδ : ∀ y, 0 ≤ δ y) (he : ∀ y, 0 ≤ ε y)
    (h : ∀ y a b, Active s(a,b) y → OrderedPatterns y a b p (δ y))
    (hf : ∀ y, P23S3.FError y p (ε y))
    (avg : J ((n:ℝ)*q) g hN hs ≤ 4*((m+1:ℕ):ℝ)+4 →
      E_star g hs (fun y _ => δ y) ≤ d ∧ E_star g hs (fun y _ => ε y) ≤ e) :
    0 ≤ budget n (m+1) η d e ∧
    (J ((n:ℝ)*q) g hN hs ≤ 4*((m+1:ℕ):ℝ)+4 →
      (1-p)^2 - budget n (m+1) η d e ≤
        2*Z₀ (k := k) g / ((n:ℝ)*q*S (k := k) g)) := by
  constructor
  · unfold budget correction
    positivity
  intro hj
  obtain ⟨h1,h2⟩ := avg hj
  have le := seatError_le g hn hq hs hη hp δ ε hδ he h1 h2
  exact (sub_le_sub_left le _).trans
    (seat_of_patterns g hr hn hq hnr (hη.trans_le hp) hp' hd hs δ ε hδ he h hf).2

abbrev Third (n r : ℕ) := Option (Fin (r-1)) → Fin n
abbrev Orders := Σ i : Seat k r, Fin (r-1) ≃ P23S1.residual x i

def vertices (t : Orders x) : Third n r
  | none => label x t.1
  | some j => (t.2 j).val

def others (v : Third n r) := univ.image fun j => v (some j)

lemma others_vertices (t : Orders x) :
    others (vertices x t) = P23S1.residual x t.1 := by
  ext v
  simp only [others,mem_image,mem_univ,true_and,vertices]
  constructor
  · rintro ⟨j,rfl⟩
    exact (t.2 j).property
  · intro h
    exact ⟨t.2.symm ⟨v,h⟩,by simp⟩

lemma vertices_inj : Function.Injective (vertices x) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hij : i = j := (labeled_seating x).inj _ _ (congrFun h none)
    ((others_vertices x ⟨i,e⟩).symm.trans ((congrArg others h).trans (others_vertices x ⟨j,f⟩)))
  subst j
  have : e = f := Equiv.ext fun a => Subtype.ext (congrFun h (some a))
  subst f
  rfl

lemma vertices_range (v : Third n r) (h : ind (edges x) (others v) (v none) ≠ 0) :
    v ∈ Set.range (vertices x) := by
  have hi : v none ∉ others v ∧ insert (v none) (others v) ∈ edges x := by
    by_contra hn
    exact h (if_neg hn)
  obtain ⟨e,he,eq⟩ := mem_map.mp hi.2
  obtain ⟨b,rfl⟩ := mem_family_iff.mp he
  change blockVerts x.val b = insert (v none) (others v) at eq
  obtain ⟨j,hj⟩ := mem_blockVerts_iff.mp (show v none ∈ blockVerts x.val b by simp [eq])
  let i : Seat k r := (b,j)
  have hr : P23S1.residual x i = others v := by
    change (blockVerts x.val b).erase (vertexAt x.val b j) = _
    rw [hj,eq,erase_insert hi.1]
  let f : Fin (r-1) → P23S1.residual x i := fun a =>
    ⟨v (some a),by rw [hr]; exact mem_image_of_mem _ (mem_univ a)⟩
  have sur : Function.Surjective f := by
    rintro ⟨w,hw⟩
    rw [hr] at hw
    obtain ⟨a,_,ha⟩ := mem_image.mp hw
    exact ⟨a,Subtype.ext ha⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨sur,by simp [(labeled_seating x).card_Q]⟩
  refine ⟨⟨i,Equiv.ofBijective f bij⟩,?_⟩
  funext a
  cases a
  · exact hj
  · rfl


lemma good_vertices (t : Orders x) :
    P23S2.Good (roots x a b) (vertices x t) ↔
      Disjoint (roots x a b) (blockVerts x.val t.1.1) := by
  have hi := (labeled_seating x).input t.1
  have inj : Function.Injective (vertices x t) := by
    rintro (_|j) (_|l) h
    · rfl
    · exact False.elim (hi.1 (show label x t.1 ∈ P23S1.residual x t.1 from
        (show label x t.1 = (t.2 l).val from h).symm ▸ (t.2 l).property))
    · exact False.elim (hi.1 (show label x t.1 ∈ P23S1.residual x t.1 from
        (show (t.2 j).val = label x t.1 from h) ▸ (t.2 j).property))
    · exact congrArg some (t.2.injective (Subtype.ext h))
  rw [P23S2.Good,and_iff_right inj,disjoint_left]
  constructor
  · intro h w hw hm
    by_cases e : w = label x t.1
    · subst w
      exact h none hw
    have hv : w ∈ P23S1.residual x t.1 := mem_erase.mpr ⟨e,hm⟩
    obtain ⟨j,hj⟩ := t.2.surjective ⟨w,hv⟩
    apply h (some j)
    change (t.2 j).val ∈ _
    rwa [hj]
  · intro h i hi'
    apply h hi'
    cases i with
    | none => exact here x t.1
    | some j => exact mem_of_mem_erase (t.2 j).property

def tupleAverage (D : Finset (Fin 5)) : ℝ :=
  (∑ v : Third n r, if P23S2.Good (roots x a b) v then
    ind (edges x) (others v) (v none) *
    ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D, tupleTest x a b (v none) (others v) j
    else 0) / ((n-(roots x a b).card).descFactorial r : ℝ)


theorem ordered_eq_tuple (D : Finset (Fin 5)) :
    orderedAverage x a b D = tupleAverage x a b D := by
  let F (t : Orders x) := if Disjoint (roots x a b) (blockVerts x.val t.1.1) then
    ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D, test x a b t.1 j else 0
  let G (v : Third n r) := if P23S2.Good (roots x a b) v then
    ind (edges x) (others v) (v none) *
      ∏ j ∈ ({0} : Finset (Fin 5)) ∪ D, tupleTest x a b (v none) (others v) j else 0
  have off (v) (h : v ∉ Set.range (vertices x)) : G v = 0 := by
    have z := not_ne_iff.mp (mt (vertices_range x v) h)
    simp [G,z]
  have on (t) : F t = G (vertices x t) := by
    have z : ind (edges x) (P23S1.residual x t.1) (label x t.1) = 1 :=
      if_pos ((labeled_seating x).input _)
    simp only [F,G,good_vertices,others_vertices,vertices,z,one_mul,test]
  unfold orderedAverage tupleAverage
  congr 1
  refine Eq.trans ?_ (Fintype.sum_of_injective _ (vertices_inj x) F G off on)
  rw [Fintype.sum_sigma,far,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : Disjoint (roots x a b) (blockVerts x.val i.1) <;> simp [F,h]

theorem orderedPatterns_iff {p δ : ℝ} :
    OrderedPatterns x a b p δ ↔ ∀ D ⊆ holes,
      |tupleAverage x a b D - p ^ (({0} : Finset (Fin 5)) ∪ D).card| ≤ δ := by
  simp only [OrderedPatterns,ordered_eq_tuple]

end
end RHM.Parts.P25S2

