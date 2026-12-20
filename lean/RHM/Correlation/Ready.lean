import RHM.Correlation.RowMean
import RHM.Correlation.Signed

namespace RHM.Correlation
open Finset Parts.P20S2 Parts.P20S4 Codegree P12S1 Seats
noncomputable section
variable (s : Parameters) [NeZero s.n] {k : ℕ}
local notation "X" => State s.n s.r s.d
local notation "Z" => SimpleArr s.n s.d k s.r
local notation "A" => Fin s.n

def entryError := ((s.r:ℝ)*s.r+s.r+2*cost s.r+2*penalty s.r)/s.n

def squareError := squareCost s.n s.r (entryError s) (2*s.r+2)

def rowError (η : ℝ) (x : X) :=
  squareError s + 4*Herror s x η + 2*Real.sqrt (globalV s.p x)

def rowMax (x : X) := univ.sup' univ_nonempty (fun i : A => rowV s.p i x)

def signedError (η : ℝ) (x : X) :=
  entryError s + 2*Herror s x η + 2*Real.sqrt (rowMax s x)

theorem row_interior (z : Z) (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2) (hA : 0 < s.A)
    {η : ℝ} (hη : 0 < η) (hpη : η ≤ s.p)
    (hsize : 2 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n) (i : A) :
    let x := family z.val z.property
    Vertex.c s.r * rowV s.p i x - rowError s η x ≤
      L (rowV s.p i) z / ((s.n:ℝ)*s.d) := by
  intro x
  have hu : s.p ≤ 1 := by linarith
  have hn : 0 ≤ entryError s := by unfold entryError cost penalty; positivity
  have hN : ((s.n:ℝ)*s.d) = s.N := by simp [Parameters.N,hd]
  have hc : 0 ≤ ((s.r-1:ℕ):ℝ)*(1-s.p) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu)
  have h := row_from_action s z hd hq hr hu i hn hc
    (fun j hij => by rw [hN]; exact drift s hr hq hd hA hu z i j hij)
    (E := Herror s x η) (fun j => H_concrete s x hd hq hη hpη hu hr i j)
  have ht := Vertex.row_lower s x hd hq hr (NeZero.pos _) hp hsize i
  have hv : 0 ≤ rowV s.p i x := by
    unfold rowV mean
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (show Vertex.c s.r ≤ 2*mean (w s x i) by linarith) hv) le_rfl) h

theorem row_ready (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2) (hA : 0 < s.A)
    {η : ℝ} (hη : 0 < η) (hpη : η ≤ s.p)
    (hsize : 2 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n) :
    Observables.Bounds (fun x i => rowV s.p i x) (peak (rowV s.p))
      (fun z : Z => rowError s η (family z.val z.property))
      s.N (2*stepSize s.n s.r) (8*s.r) (Vertex.c s.r) (Vertex.c s.r) := by
  rw [← show ((s.n:ℝ)*s.d) = s.N by simp [Parameters.N,hd]]
  exact row_bounds (hη.le.trans hpη) (by linarith) hr (by omega) _
    (fun z i => row_interior s z hd hq hr hp hA hη hpη hsize i)

theorem signed_ready [Nonempty (SignedPair s.n)] (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2) (hA : 0 < s.A)
    {η : ℝ} (hη : 0 < η) (hpη : η ≤ s.p) :
    Observables.Bounds (fun x a => signedB s.p a x) (peak (signedB s.p))
      (fun z : Z => signedError s η (family z.val z.property))
      s.N (stepSize s.n s.r) (4*s.r) 1 (2+2*((s.r-1:ℕ):ℝ)) := by
  rw [← show ((s.n:ℝ)*s.d) = s.N by simp [Parameters.N,hd]]
  refine signed_bounds (hη.le.trans hpη) hp hr (NeZero.pos _) (by omega) rfl
    (fun z i => mean (w s (family z.val z.property) i)) ?_ _ ?_
  · intro z i
    let x := family z.val z.property
    constructor
    · unfold mean
      exact div_nonneg (sum_nonneg fun j _ => by unfold w; positivity) (Nat.cast_nonneg _)
    · exact (mean_le_mean fun j => (le_abs_self _).trans
        (state_w_abs_le_one s x hq i j)).trans_eq (mean_const _)
  · intro z i j hij σ hσ
    have hN : ((s.n:ℝ)*s.d) = s.N := by simp [Parameters.N,hd]
    rw [hN]
    exact signed_concrete s hr hq hd hA hη hpη (by linarith) z i j hij σ
      (rowMax s (family z.val z.property)) hσ (fun l =>
        le_sup' (fun u => rowV s.p u (family z.val z.property)) (mem_univ l))

theorem peak_eq [Nonempty (SignedPair s.n)] (z : Z) :
    peakB s (family z.val z.property) = peak (signedB s.p) z := by
  let x := family z.val z.property
  rw [peakB,dif_pos (NeZero.pos s.n)]
  apply le_antisymm
  · apply sup'_le
    rintro ⟨i,j⟩ _
    change (if i = j then (0:ℝ) else |B s x i j|) ≤ _
    split
    · exact peak_nonneg_signed z s.p
    next hij =>
      have h (b : Bool) : signedB s.p (⟨(i,j),hij⟩,b) x ≤ peak (signedB s.p) z :=
        le_sup' (fun a => signedB s.p a x) (mem_univ _)
      rw [abs_le]
      constructor
      · apply neg_le.mp
        simpa [signedB] using h false
      · simpa [signedB] using h true
  · unfold peak
    apply sup'_le
    rintro ⟨⟨⟨i,j⟩,hij⟩,b⟩ _
    refine le_trans ?_ (le_sup' (fun t : A × A =>
      if t.1 = t.2 then (0:ℝ) else |B s x t.1 t.2|) (mem_univ (i,j)))
    change i ≠ j at hij
    cases b
    · simpa [signedB,hij] using neg_le_abs (B s x i j)
    · simpa [signedB,hij] using le_abs_self (B s x i j)

theorem row_weighted {W : (X → ℝ) → ℝ} {budget deleted : ℝ}
    (hw : Parts.P19S1.Admissible s W budget deleted)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η lam : ℝ} (hη : 0 < η) (hpη : η ≤ s.p) (hlam : 0 < lam)
    (hsize : 2 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n) :
    Vertex.c s.r * W (rowMax s) ≤ W (fun x => |rowError s η x|) + budget/lam +
      max (Vertex.c s.r) 0 * (Real.log s.n/lam) +
      RHM.Drift.cost lam (2*stepSize s.n s.r) (8*s.r) deleted := by
  obtain ⟨k,I,inst,v,G,sub,rev,loss,hm,en,eq⟩ := hw
  have hN : 0 < (s.N:ℝ) := by
    have hn := NeZero.pos s.n
    unfold Parameters.N
    positivity
  have h := Observables.maximum (row_ready s (k := k) hd hq hr hp hA hη hpη hsize)
    hN hlam (by unfold stepSize; positivity) v G sub rev loss hm en
  rw [eq,eq]
  simpa only [Fintype.card_fin] using h

theorem signed_weighted [Nonempty (SignedPair s.n)] {W : (X → ℝ) → ℝ} {budget deleted : ℝ}
    (hw : Parts.P19S1.Admissible s W budget deleted)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η lam : ℝ} (hη : 0 < η) (hpη : η ≤ s.p) (hlam : 0 < lam) :
    W (peakB s) ≤ W (fun x => |signedError s η x|) + budget/lam +
      max (2+2*((s.r-1:ℕ):ℝ)) 0 * (Real.log (Fintype.card (SignedPair s.n))/lam) +
      RHM.Drift.cost lam (stepSize s.n s.r) (4*s.r) deleted := by
  obtain ⟨k,I,inst,v,G,sub,rev,loss,hm,en,eq⟩ := hw
  have hN : 0 < (s.N:ℝ) := by
    have hn := NeZero.pos s.n
    unfold Parameters.N
    positivity
  have h := Observables.maximum (signed_ready s (k := k) hd hq hr hp hA hη hpη)
    hN hlam (by unfold stepSize; positivity) v G sub rev loss hm en
  rw [eq,eq]
  simp only [one_mul] at h
  unfold Parts.P19S1.lift
  simp only [peak_eq s]
  exact h

theorem xi_interior_bound [Nonempty (SignedPair s.n)] {W : (X → ℝ) → ℝ}
    {budget deleted : ℝ} (hw : Parts.P19S1.Admissible s W budget deleted)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r) (hp : s.p ≤ 1/2)
    (hA : 0 < s.A) {η lam : ℝ} (hη : 0 < η) (hpη : η ≤ s.p) (hlam : 0 < lam) :
    W (Patterns.xi s) ≤ (W (fun x => |signedError s η x|) + budget/lam +
      max (2+2*((s.r-1:ℕ):ℝ)) 0 * (Real.log (Fintype.card (SignedPair s.n))/lam) +
      RHM.Drift.cost lam (stepSize s.n s.r) (4*s.r) deleted)/η +
      ((s.r-1).factorial:ℝ)/η/s.n :=
  (weighted_xi_le s hw (NeZero.pos _) hd hq hη hpη).trans
    (add_le_add (div_le_div_of_nonneg_right
      (signed_weighted s hw hd hq hr hp hA hη hpη hlam) hη.le)
      (collision_ratio_le s hr (NeZero.pos _) hq hη hpη))

end
end RHM.Correlation
