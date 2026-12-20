import RHM.Correlation.Signed
import RHM.Correlation.Positive

namespace RHM.Parts.P20S4
open Finset P12S1 Seats P17S1 P17S2 P20S2 Codegree Correlation
noncomputable section
variable (s : Parameters) [NeZero s.n] {k : ℕ}
local notation "Vtx" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "Z" => SimpleArr s.n s.d k s.r

def meanError (x : X) := LowerDegrees.R s (s.r-1) x +
  (((s.r-1).choose 2 : ℕ) : ℝ) / s.n

lemma root_average (x : X) (hr : 2 ≤ s.r) (a : T) (ha : Function.Injective a) :
    mean (fun i => centered s i a x) = C (s.r-1) (univ.image a) x - s.p := by
  let I := univ.image a
  have hc : I.card = s.r-1 := by simp [I,card_image_of_injective _ ha]
  let F := fun v : Vtx => if insert v I ∈ edgeSets x then (1:ℝ) else 0
  have eq : (fun i => centered s i a x) = fun i => F i - s.p :=
    funext fun i => center_set s x i a
  rw [eq,mean_sub,mean_const]
  congr 1
  change mean F = C (s.r-1) I x
  have hs : ∑ v, F v = ∑ v ∈ univ \ I, F v := by
    symm
    apply sum_subset sdiff_subset
    intro v hv h
    have hvI : v ∈ I := by simpa [hv] using h
    have no : I ∉ edgeSets x := fun he => by
      have := edgeSets_card x _ he
      omega
    simp [F,insert_eq_of_mem hvI,no]
  have hF (v : Vtx) (hv : v ∈ univ \ I) : F v = (edgeCount (edgeSets x) (insert v I) : ℝ) := by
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

theorem rowMean_concrete (x : X) (hr : 2 ≤ s.r) (hp : s.p ≤ 1) (i : Vtx) :
    |rowMean (B s x) i| ≤ meanError s x := by
  change |rowMean (gram (fun j a => centered s j a x)) i| ≤ _
  rw [rowMean_gram]
  let R := LowerDegrees.R s (s.r-1) x
  have u (a : T) := centered_unit s x hp i a
  have h := collisions (NeZero.pos s.n) (by omega : 0 < s.r-1) ∅
    (fun a : T => centered s i a x * mean (fun j => centered s j a x))
    (LowerDegrees.Rpos s (s.r-1) x) zero_le_one
  have hg (a : T) (ha : P23S2.Good ∅ a) :
      |centered s i a x * mean (fun j => centered s j a x)| ≤ R := by
    rw [abs_mul,root_average s x hr a ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (u a)).trans
      (Patterns.code_le s (NeZero.pos _) x _ (by simp [card_image_of_injective _ ha.1]))
  have hb (a : T) : |centered s i a x * mean (fun j => centered s j a x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (u a)).trans ((abs_mean_le _).trans
      ((mean_le_mean fun j => centered_unit s x hp j a).trans (mean_const _).le))
  simpa [meanError] using h hg hb

def entryCost := ((s.r:ℝ)*s.r+s.r + 2*cost s.r + 2*penalty s.r)/s.n
def sqCost := squareCost s.n s.r (entryCost s) (2*s.r+2)
def gapC := (Vertex.c s.r / 2) * (Vertex.c s.r / 8) / (Vertex.c s.r / 2 + 4)

lemma off_action (hr : 2 ≤ s.r) (hq : 0 < s.q) (hd : s.d = s.q)
    (hA : 0 < s.A) (hp : s.p ≤ 1) (z : Z) (i j : Vtx) (hij : i ≠ j) :
    |L (matrixB s.p i j) z / ((s.n:ℝ)*s.d) -
      corrAction s (family z.val z.property) i j| ≤ entryCost s := by
  rw [show (s.n:ℝ)*s.d = (s.n:ℝ)*s.q by rw [hd]]
  have h := Correlation.drift s hr hq hd hA hp z i j hij
  simp only [Parameters.N,Nat.cast_mul] at h
  exact h


structure Interior (η : ℝ) : Prop where
  hr : 2 ≤ s.r
  hq : 0 < s.q
  hd : s.d = s.q
  hA : 0 < s.A
  hη : 0 < η
  hp : η ≤ s.p
  hu : s.p ≤ 1/2

def globalCut (η : ℝ) := 8 * ((s.r-1).factorial : ℝ) / (Vertex.c s.r * η)
def rowCut := 2 * ((s.r-1:ℕ):ℝ) / Vertex.c s.r

lemma row_unit (x : X) (hp : s.p ≤ 1) (i : Vtx) : rowV s.p i x ≤ 1 := by
  refine (mean_le_mean (g := fun _ => (1:ℝ)) fun j => ?_).trans (mean_const _).le
  change B s x i j ^ 2 ≤ 1
  rw [← sq_abs]
  have h : |B s x i j| ≤ 1 := state_corrB_abs_le_one s x (by unfold Parameters.p; positivity) hp i j
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

variable {η : ℝ}

def globalErr (η : ℝ) (x : X) := 4 * gapC s * meanError s x ^ 2 + sqCost s + 4*gapC s*(globalCut s η / s.n)
def rowErr (η : ℝ) (x : X) :=
  sqCost s + 4 * Herror s x η + 2 * Real.sqrt (globalV s.p x) + Vertex.c s.r * (rowCut s / s.n)

theorem global_concrete (h : Interior s η) (k : ℕ) :
    Observables.Bounds (fun x (_ : Unit) => globalV s.p x)
      (fun z : SimpleArr s.n s.d k s.r => globalV s.p (family z.val z.property))
      (fun z => globalErr s η (family z.val z.property))
      ((s.n:ℝ)*s.d) (2 * stepSize s.n s.r) (8*s.r) (4*gapC s) (4*gapC s) := by
  have hp := h.hη.le.trans h.hp
  have hu : s.p ≤ 1 := h.hu.trans (by norm_num)
  have hd := h.hd
  have hq := h.hq
  apply global_bounds hp hu h.hr (by omega)
  intro z
  let x := family z.val z.property
  have hv := Vertex.c_pos h.hr
  have hn : (0:ℝ) < s.n := by exact_mod_cast NeZero.pos s.n
  have hη := h.hη
  have hc : 0 ≤ gapC s := by unfold gapC; positivity
  have base (c : ℝ) (hc0 : 0 ≤ c) (hk : Poincare (K s x) c) :=
    global_from_action s z hd hq h.hr hu
      (by unfold entryCost cost penalty; positivity : 0 ≤ entryCost s) hc0
      (off_action s h.hr hq hd h.hA hu z) hk (rowMean_concrete s x h.hr hu)
      (quadForm_opGram_nonneg (linkZ s x) (A := freeOperator s x) (freeOperator_nonneg s x))
  change 4 * gapC s * globalV s.p x - globalErr s η x ≤ _
  unfold globalErr sqCost
  by_cases large : globalCut s η ≤ s.n
  · unfold globalCut at large
    have hl := (div_le_iff₀ (by positivity : 0 < Vertex.c s.r * η)).mp large
    rw [mul_comm (s.n:ℝ)] at hl
    have g := base _ hc (state_poincare s x hd hq h.hr (NeZero.pos _) h.hu hη h.hp hl)
    rw [← sub_sub,← sub_sub]
    exact (sub_le_self _ (by unfold globalCut; positivity)).trans g
  · have hk : Poincare (K s x) 0 := by
      intro f
      rw [zero_mul,show K s x f = P18S2.vertexOp (w s x) f by
        funext i; simp only [K,P18S2.vertexOp,Fintype.card_fin]]
      rw [P18S2.inner_vertexOp_eq _ _ (Vertex.w_symm s x)]
      exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (by unfold w; positivity) (sq_nonneg _)) (by positivity)
    have g := base 0 le_rfl hk
    simp only [zero_mul,mul_zero,sub_zero,zero_sub] at g
    have v : globalV s.p x ≤ 1 := (mean_le_mean (row_unit s x hu)).trans (mean_const _).le
    have t : 1 ≤ globalCut s η / s.n := (le_div_iff₀ hn).mpr (by simpa using (le_of_not_ge large))
    have e := mul_le_mul_of_nonneg_left (v.trans t) (by positivity : 0 ≤ 4*gapC s)
    refine le_trans ?_ g
    linarith only [e,mul_nonneg (by positivity : 0 ≤ 4*gapC s) (sq_nonneg (meanError s x))]

theorem row_concrete (h : Interior s η) (k : ℕ) :
    Observables.Bounds (fun x i => rowV s.p i x)
      (fun z : SimpleArr s.n s.d k s.r => peak (rowV s.p) z)
      (fun z => rowErr s η (family z.val z.property))
      ((s.n:ℝ)*s.d) (2 * stepSize s.n s.r) (8*s.r) (Vertex.c s.r) (Vertex.c s.r) := by
  have hp := h.hη.le.trans h.hp
  have hu : s.p ≤ 1 := h.hu.trans (by norm_num)
  have hd := h.hd
  have hq := h.hq
  apply row_bounds hp hu h.hr (by omega)
  intro z i
  let x := family z.val z.property
  have g := row_from_action s z hd hq h.hr hu i
    (by unfold entryCost cost penalty; positivity : 0 ≤ entryCost s)
    (mul_nonneg (Nat.cast_nonneg (s.r-1)) (sub_nonneg.mpr hu))
    (off_action s h.hr hq hd h.hA hu z i)
    (H_concrete s x hd hq h.hη h.hp hu h.hr i)
  have hc := Vertex.c_pos h.hr
  have hv : 0 ≤ rowV s.p i x := by
    unfold rowV mean
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  change Vertex.c s.r * rowV s.p i x - rowErr s η x ≤ _
  unfold rowErr sqCost
  refine le_trans ?_ g
  by_cases wide : rowCut s ≤ s.n
  · unfold rowCut at wide
    have hl := (div_le_iff₀ hc).mp wide
    rw [mul_comm (s.n:ℝ)] at hl
    have t := Vertex.row_lower s x hd hq h.hr (NeZero.pos _) h.hu hl i
    have e := mul_le_mul_of_nonneg_right (show Vertex.c s.r ≤ 2 * mean (w s x i) by linarith) hv
    have q : 0 ≤ Vertex.c s.r * (rowCut s / s.n) := by unfold rowCut; positivity
    linarith only [e,q]
  · have t : 1 ≤ rowCut s / s.n := (le_div_iff₀ (by exact_mod_cast NeZero.pos s.n : (0:ℝ) < s.n)).mpr
      (by simpa using (le_of_not_ge wide))
    have hw : 0 ≤ mean (w s x i) := by unfold mean w; positivity
    linarith only [mul_le_mul_of_nonneg_left ((row_unit s x hu i).trans t) hc.le,
      mul_nonneg hw hv]

def signedErr (η : ℝ) (z : Z) :=
  entryCost s + 2 * Herror s (family z.val z.property) η +
    2 * Real.sqrt (peak (rowV s.p) z)

theorem component_concrete [Nonempty (SignedPair s.n)] (h : Interior s η) (k : ℕ) :
    Observables.Bounds (fun x a => signedB s.p a x)
      (fun z : SimpleArr s.n s.d k s.r => peak (signedB s.p) z) (signedErr s η)
      ((s.n:ℝ)*s.d) (stepSize s.n s.r) (4*s.r) 1 (2+2*((s.r-1:ℕ):ℝ)) := by
  have hd := h.hd
  have hq := h.hq
  have hu : s.p ≤ 1 := h.hu.trans (by norm_num)
  refine signed_bounds (h.hη.le.trans h.hp) h.hu h.hr (NeZero.pos _) (by omega)
    (c := 2 * ((s.r-1:ℕ):ℝ) * (1-s.p)) rfl (fun z i => mean (w s (family z.val z.property) i)) ?_ _ ?_
  · intro z i
    constructor
    · unfold mean w
      positivity
    · exact (mean_le_mean fun j => (le_abs_self _).trans
        (state_w_abs_le_one s _ hq i j)).trans (mean_const _).le
  · intro z i j hij σ hσ
    have hm (l : Vtx) : rowV s.p l (family z.val z.property) ≤ peak (rowV s.p) z :=
      le_sup' (fun u => rowV s.p u (family z.val z.property)) (mem_univ l)
    have g := signed_concrete s h.hr hq hd h.hA h.hη h.hp hu z i j hij σ
      (peak (rowV s.p) z) hσ hm
    rw [show (s.n:ℝ)*s.d = (s.N:ℝ) by simp only [Parameters.N,Nat.cast_mul,hd]]
    exact g

end
end RHM.Parts.P20S4

namespace RHM.Parts.P20S4
open Finset P12S1 Correlation
variable (s : Parameters) [NeZero s.n] {k : ℕ}

theorem signedPair_nonempty (hn : 2 ≤ s.n) : Nonempty (SignedPair s.n) :=
  ⟨(⟨(⟨0,by omega⟩,⟨1,by omega⟩), by simp⟩,true)⟩

set_option maxHeartbeats 800000 in
theorem peak_eq_peakB [Nonempty (SignedPair s.n)] (z : SimpleArr s.n s.d k s.r) :
    peak (signedB s.p) z = peakB s (family z.val z.property) := by
  let x := family z.val z.property
  let f := fun a : Fin s.n × Fin s.n => if a.1 = a.2 then 0 else |B s x a.1 a.2|
  unfold peakB
  rw [dif_pos (NeZero.pos s.n)]
  change peak (signedB s.p) z = univ.sup' univ_nonempty f
  apply le_antisymm
  · apply sup'_le
    intro a _
    refine le_trans ?_ (le_sup' f (mem_univ a.1.val))
    unfold f
    rw [if_neg a.1.property]
    change (if a.2 then (1:ℝ) else -1) * B s x a.1.val.1 a.1.val.2 ≤ _
    split
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  · apply sup'_le
    intro a _
    unfold f
    split
    · exact peak_nonneg_signed z s.p
    next ha =>
      have h (b : Bool) : signedB s.p (⟨a,ha⟩,b) x ≤ peak (signedB s.p) z :=
        le_sup' (fun j => signedB s.p j x) (mem_univ ((⟨a,ha⟩,b) : SignedPair s.n))
      change |matrixB s.p a.1 a.2 x| ≤ _
      rw [abs_le]
      have ht := h true
      have hf := h false
      simp [signedB] at ht hf
      exact ⟨by linarith,ht⟩
end RHM.Parts.P20S4
