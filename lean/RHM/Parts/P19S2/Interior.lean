import RHM.LowerDegrees
import RHM.Parts.P19S2.Windows

/-! Finite, law-independent upper bounds for interior codegrees. -/
namespace RHM.Parts.P19S2.SeatInterior
open Finset Real Filter P19S1 RHM.LowerDegrees Windows
noncomputable section

/-- For order l+1 and a frozen roots, u bounds the order-l deviation. -/
def rootBound (n r l : ℕ) (K D u : ℝ) : ℕ → ℝ
  | 0 => budget n 0 (slope r (l+1)) K (2 * alpha r (l+1)) (4*r) D
      (freeErr r l) (slope r (l+1) * u)
  | a+1 => budget n (a+1) (rootSlope r (a+1)) K (2 * alpha r (l+1)) (4*r) D
      (err r (l+1)) (2 * ((a+1:ℕ):ℝ) * √(rootBound n r l K D u a))

/-- Order one is exact by regularity. Order zero is unused. -/
def deviationBound (n r : ℕ) (K D : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | l+2 => √(rootBound n r (l+1) K D (deviationBound n r K D (l+1)) (l+2))

variable {s : Parameters} {W : (X s → ℝ) → ℝ} {K D η : ℝ} {l a : ℕ}

theorem rootBound_spec (h : Regime s) (hw : Admissible s W K D)
    (hp : η ≤ s.p) (hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n)
    (hl : l+1 < s.r) {u : ℝ} (hu : W (R s l) ≤ u) (ha : a ≤ l+1) :
    W (peak s (l+1) a) ≤ rootBound s.n s.r l K D u a := by
  induction a with
  | zero =>
    have hg := gap_pos h.rank
    have pos : 0 < slope s.r (l+1) := by unfold RHM.LowerDegrees.slope; positivity
    rw [rootBound]
    exact budget_le pos (mul_le_mul_of_nonneg_left hu pos.le)
      (free_step s h hw hl (interior_regime s h hp hs)).2
  | succ a ih =>
    have hc := Vertex.c_pos h.rank
    have pos : 0 < rootSlope s.r (a+1) := by unfold rootSlope; positivity
    rw [rootBound]
    exact budget_le pos (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ih (by omega)))
      (by positivity)) (rooted_step s h hw hl ha).2

theorem deviationBound_spec (h : Regime s) (hw : Admissible s W K D)
    (hp : η ≤ s.p) (hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n)
    (lo : 1 ≤ l) (hl : l < s.r) :
    W (R s l) ≤ deviationBound s.n s.r K D l := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero => rw [first s hw h.small, deviationBound]
    | succ j =>
      rw [deviationBound]
      exact (terminal s hw (n_pos s h) _).2.trans
        (Real.sqrt_le_sqrt (rootBound_spec h hw hp hs hl (ih (by omega) (by omega)) le_rfl))

theorem rootBound_zero (r l a : ℕ) (K D : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n => rootBound n r l K D (u n) a) atTop (nhds 0) := by
  induction a with
  | zero =>
    simp only [rootBound]
    apply budget_zero
    simpa only [mul_zero] using hu.const_mul (slope r (l+1))
  | succ a ih =>
    simp only [rootBound]
    apply budget_zero
    simpa only [sqrt_zero,mul_zero] using ih.sqrt.const_mul (2 * ((a+1:ℕ):ℝ))

theorem deviationBound_zero (r l : ℕ) (K D : ℝ) :
    Tendsto (fun n => deviationBound n r K D l) atTop (nhds 0) := by
  induction l with
  | zero => simp [deviationBound]
  | succ l ih =>
    cases l with
    | zero => simp [deviationBound]
    | succ j =>
      simpa only [deviationBound,sqrt_zero] using
        (rootBound_zero r (j+1) (j+2) K D ih).sqrt

/-- A single bound for the sum over all nontrivial orders. -/
def totalBound (n r : ℕ) (K D : ℝ) :=
  ∑ l ∈ Ico 1 r, deviationBound n r K D l

theorem totalBound_zero (r : ℕ) (K D : ℝ) :
    Tendsto (fun n => totalBound n r K D) atTop (nhds 0) := by
  simpa only [totalBound,sum_const_zero] using
    (tendsto_finset_sum (Ico 1 r) (fun l _ => deviationBound_zero r l K D))

open P21S2 (wavg wavg_sum wavg_mono)

/-- The test can depend on the state. In particular it can select both
the order and the tuple after inspecting the realization. -/
theorem simultaneous (h : Regime s) (hw : Admissible s W K D)
    (hp : η ≤ s.p) (hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n)
    (f : X s → ℝ) (hf : ∀ x, ∃ l, 1 ≤ l ∧ l < s.r ∧ f x ≤ R s l x) :
    W f ≤ totalBound s.n s.r K D := by
  have pt (x : X s) : f x ≤ ∑ l ∈ Ico 1 s.r, R s l x := by
    obtain ⟨l,lo,hi,le⟩ := hf x
    exact le.trans (single_le_sum (fun j _ => Rpos s j x) (mem_Ico.mpr ⟨lo,hi⟩))
  have bd : (∑ l ∈ Ico 1 s.r, W (R s l)) ≤ totalBound s.n s.r K D :=
    sum_le_sum fun l hl => deviationBound_spec h hw hp hs (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
  apply le_trans _ bd
  obtain ⟨Ω,inst,μ,v,project,hm,hpos,eq⟩ := represent s hw
  simp_rw [eq]
  rw [← wavg_sum μ v (Ico 1 s.r) (fun l x => R s l (project x))]
  exact wavg_mono μ v _ _ hm hpos (fun x => pt _)

open Classical in
def bad (s : Parameters) (t : ℝ) (x : X s) : ℝ :=
  if ∃ l, 1 ≤ l ∧ l < s.r ∧ ∃ p : Fin l → Fin s.n, Function.Injective p ∧
      t ≤ |Codegree.C l (univ.image p) x - s.p| then 1 else 0

theorem tail_bound (h : Regime s) (hw : Admissible s W K D)
    (hp : η ≤ s.p) (hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n)
    {t : ℝ} (ht : 0 < t) :
    W (bad s t) ≤ totalBound s.n s.r K D / t := by
  rw [le_div_iff₀ ht,mul_comm]
  have eq : t * W (bad s t) = W (fun x => t * bad s t x) := by
    obtain ⟨Ω,inst,μ,v,project,hm,hpos,e⟩ := represent s hw
    rw [e,e]
    simpa only [add_zero] using
      (wavg_affine μ v (fun x => bad s t (project x)) t 0 hpos).symm
  rw [eq]
  apply simultaneous h hw hp hs
  intro x
  unfold bad
  split
  · next hbad =>
      obtain ⟨l,lo,hi,p,inj,le⟩ := hbad
      exact ⟨l,lo,hi,by rw [mul_one]; exact le.trans (deviation_le s (n_pos s h) x p inj)⟩
  · exact ⟨1,le_rfl,h.rank,by rw [mul_zero]; exact Rpos s 1 x⟩

/-- One threshold for every admissible law, every interior degree and every
order. The exceptional event permits state-dependent tuples and orders. -/
theorem uniform_tail (r : ℕ) (hr : 2 ≤ r) (K D : ℝ)
    {η t ε : ℝ} (hη : 0 < η) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Parameters) (W : (X s → ℝ) → ℝ),
      s.n = n → s.r = r → s.d = s.q → 0 < s.q → 0 < s.A →
      η ≤ s.p → s.p ≤ 1/2 → Admissible s W K D → W (bad s t) < ε := by
  have hc := Vertex.c_pos hr
  have big (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)
  have small := (totalBound_zero r K D).eventually (gt_mem_nhds (mul_pos he ht))
  filter_upwards [small, eventually_ge_atTop r, big (4*((r-1:ℕ):ℝ)/Vertex.c r),
    big (8*((r-1).factorial:ℝ)/(Vertex.c r * η))] with n hn size row relay
  intro s W en er hd hq hA hp half hw
  have h : Regime s := by
    refine ⟨hd,hq,by rw [er]; exact hr,by rw [er,en]; exact size,half,hA,?_⟩
    rw [er,en,mul_comm (Vertex.c r)]
    exact (div_le_iff₀ hc).mp row
  have hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n := by
    rw [er,en,mul_comm (Vertex.c r * η)]
    exact (div_le_iff₀ (by positivity)).mp relay
  refine lt_of_le_of_lt (tail_bound h hw hp hs ht) ?_
  rw [en,er,div_lt_iff₀ ht]
  exact hn

end
end RHM.Parts.P19S2.SeatInterior
