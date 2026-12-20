import RHM.Correlation.Estimate
import RHM.Correlation.Positive
namespace RHM.Correlation
open Finset Parts.P20S2 Codegree P17S1 P17S2 Classical
noncomputable section
variable (s : Parameters) [NeZero s.n]
local notation "Vtx" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n

/-- Average the root while keeping a distinct residual tuple fixed. -/
theorem root_average (x : X) (hr : 2 ≤ s.r) (a : T) (ha : Function.Injective a) :
    mean (fun j : Vtx => centered s j a x) = C (s.r-1) (univ.image a) x - s.p := by
  let I := univ.image a
  have hc : I.card = s.r-1 := by simp [I,card_image_of_injective _ ha]
  let F := fun v : Vtx => if insert v I ∈ edgeSets x then (1:ℝ) else 0
  have eq : (fun j : Vtx => centered s j a x) = fun v => F v - s.p := by
    funext v
    exact center_set s x v a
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
  have hF (v : Vtx) (hv : v ∈ univ \ I) : F v = (edgeCount (edgeSets x) (insert v I) : ℝ) := by
    have c : (insert v I).card = s.r := by
      rw [card_insert_of_not_mem (mem_sdiff.mp hv).2]; omega
    have h : C s.r (insert v I) x = F v := by
      simpa only [Observables.ind, ← edge_mem] using full s ⟨_,c⟩ x
    rw [← h]
    simp [C,Y]
  unfold mean
  rw [hs,sum_congr rfl hF,← Nat.cast_sum,state_sum_edgeCount_insert,hc,Fintype.card_fin]
  simp [I,C,Y,show s.r-(s.r-1) = 1 by omega,div_eq_mul_inv,mul_comm]

/-- Row averages are controlled by the actual lower-degree maximum and collisions. -/
theorem rowMean_concrete (x : X) (hr : 2 ≤ s.r) (hp : s.p ≤ 1) (i : Vtx) :
    |rowMean (B s x) i| ≤ LowerDegrees.R s (s.r-1) x +
      (((s.r-1).choose 2 : ℕ):ℝ)/s.n := by
  have eq : rowMean (B s x) i = mean (fun a : T =>
      centered s i a x * mean (fun j : Vtx => centered s j a x)) := by
    change mean (fun j : Vtx => mean (fun a : T => centered s i a x * centered s j a x)) = _
    rw [mean_comm]
    simp only [mean_const_mul]
  rw [eq]
  have unit (a : T) : |mean (fun j : Vtx => centered s j a x)| ≤ 1 :=
    (abs_mean_le _).trans ((mean_le_mean fun j => centered_unit s x hp j a).trans_eq (mean_const _))
  have hb (a : T) : |centered s i a x * mean (fun j : Vtx => centered s j a x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (centered_unit s x hp i a)).trans (unit a)
  have hg (a : T) (h : Parts.P23S2.Good ∅ a) :
      |centered s i a x * mean (fun j : Vtx => centered s j a x)| ≤ LowerDegrees.R s (s.r-1) x := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (centered_unit s x hp i a)).trans ?_
    rw [root_average s x hr a h.1]
    exact Patterns.code_le s (NeZero.pos _) x (univ.image a) (by simp [card_image_of_injective _ h.1])
  simpa only [card_empty,mul_zero,add_zero,mul_one] using
    collisions (NeZero.pos s.n) (by omega : 0 < s.r-1) ∅ _ (LowerDegrees.Rpos s _ x) zero_le_one hg hb

open P12S1 Seats

/-- The concrete global drift, with all collision, diagonal, and square errors.
Only the established vertex Poincaré inequality is an input. -/
theorem global_concrete {k : ℕ} (z : SimpleArr s.n s.d k s.r)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1)
    (hA : 0 < s.A) {c : ℝ} (hc : 0 ≤ c)
    (hk : Poincare (K s (family z.val z.property)) c) :
    let x := family z.val z.property
    let e := ((s.r:ℝ)*s.r+s.r+2*cost s.r+2*penalty s.r)/s.n
    4*c*Parts.P20S4.globalV s.p x -
      4*c*(LowerDegrees.R s (s.r-1) x + (((s.r-1).choose 2:ℕ):ℝ)/s.n)^2 -
      Parts.P20S4.squareCost s.n s.r e (2*s.r+2) ≤
      L (Parts.P20S4.globalV s.p) z / s.N := by
  intro x e
  have hn : 0 ≤ e := by unfold e cost penalty; positivity
  have off (i j : Vtx) (hij : i ≠ j) := drift s hr hq hd hA hp z i j hij
  have hN : ((s.n:ℝ)*s.d) = s.N := by simp [Parameters.N,hd]
  have h := Parts.P20S4.global_from_action s z hd hq hr hp hn hc
    (fun i j hij => by simpa only [hN] using off i j hij) hk
    (rowMean_concrete s x hr hp)
    (fun v => quadForm_opGram_nonneg (fun i a => centered s i a x)
      (A := freeOperator s x) (freeOperator_nonneg s x) v)
  simpa only [hN] using h

/-- Fully supplied global drift in the interior regime. -/
theorem global_interior {k : ℕ} (z : SimpleArr s.n s.d k s.r)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η : ℝ} (hη : 0 < η) (hpη : η ≤ s.p)
    (hsize : 8*((s.r-1).factorial:ℝ) ≤ Vertex.c s.r*η*s.n) :
    let x := family z.val z.property
    let c := LowerDegrees.gap s.r
    let e := ((s.r:ℝ)*s.r+s.r+2*cost s.r+2*penalty s.r)/s.n
    4*c*Parts.P20S4.globalV s.p x -
      4*c*(LowerDegrees.R s (s.r-1) x + (((s.r-1).choose 2:ℕ):ℝ)/s.n)^2 -
      Parts.P20S4.squareCost s.n s.r e (2*s.r+2) ≤
      L (Parts.P20S4.globalV s.p) z / s.N :=
  global_concrete s z hd hq hr (by linarith) hA (LowerDegrees.gap_pos hr).le
    (Parts.P20S4.state_poincare s _ hd hq hr (NeZero.pos _) hp hη hpη hsize)

/-- Explicit error for the first (global) weighted maximum step. -/
def globalError (x : X) : ℝ :=
  4*LowerDegrees.gap s.r *
    (LowerDegrees.R s (s.r-1) x + (((s.r-1).choose 2:ℕ):ℝ)/s.n)^2 +
  Parts.P20S4.squareCost s.n s.r
    (((s.r:ℝ)*s.r+s.r+2*cost s.r+2*penalty s.r)/s.n) (2*s.r+2)

/-- No drift premise remains in the global Bounds instance. -/
theorem global_bounds_concrete {k : ℕ}
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η : ℝ} (hη : 0 < η) (hpη : η ≤ s.p)
    (hsize : 8*((s.r-1).factorial:ℝ) ≤ Vertex.c s.r*η*s.n) :
    Observables.Bounds (fun x (_ : Unit) => Parts.P20S4.globalV s.p x)
      (fun z : SimpleArr s.n s.d k s.r => Parts.P20S4.globalV s.p (family z.val z.property))
      (fun z => globalError s (family z.val z.property))
      s.N (2*Parts.P20S4.stepSize s.n s.r) (8*s.r)
      (4*LowerDegrees.gap s.r) (4*LowerDegrees.gap s.r) := by
  have hN : ((s.n:ℝ)*s.d) = s.N := by simp [Parameters.N,hd]
  rw [← hN]
  apply Parts.P20S4.global_bounds (by unfold Parameters.p; positivity) (by linarith)
    hr (by omega) _
  intro z
  have h := global_interior s z hd hq hr hp hA hη hpη hsize
  dsimp only at h
  rw [← hN] at h
  unfold globalError
  linarith only [h]

/-- First-stage estimate under either admissible law, with explicit budgets. -/
theorem global_weighted {W : (X → ℝ) → ℝ} {budget deleted : ℝ}
    (hw : Parts.P19S1.Admissible s W budget deleted)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η lam : ℝ} (hη : 0 < η) (hpη : η ≤ s.p) (hlam : 0 < lam)
    (hsize : 8*((s.r-1).factorial:ℝ) ≤ Vertex.c s.r*η*s.n) :
    4*LowerDegrees.gap s.r * W (Parts.P20S4.globalV s.p) ≤
      W (fun x => |globalError s x|) + budget/lam +
      RHM.Drift.cost lam (2*Parts.P20S4.stepSize s.n s.r) (8*s.r) deleted := by
  obtain ⟨k,I,inst,v,G,sub,rev,loss,hm,en,eq⟩ := hw
  have hN : 0 < (s.N:ℝ) := by
    have hn := NeZero.pos s.n
    unfold Parameters.N
    positivity
  have h := Observables.maximum (global_bounds_concrete s (k := k) hd hq hr hp hA hη hpη hsize)
    hN hlam (by unfold Parts.P20S4.stepSize; positivity) v G sub rev loss hm en
  simp only [Fintype.card_unique, Nat.cast_one, Real.log_one, zero_div, mul_zero, add_zero] at h
  rw [eq,eq]
  exact h

end
end RHM.Correlation
