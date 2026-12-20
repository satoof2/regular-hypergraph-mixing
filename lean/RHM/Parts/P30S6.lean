import RHM.Main.Final
import RHM.Parts.P25S6
import RHM.Parts.P25S7
import RHM.Parts.P26S7

namespace RHM.Parts.P30S6
open Filter P19S1 Pairs P26S6
noncomputable section

/-- The vertex count may grow along any sequence. -/
def WeightedPeak (r : ℕ) : Prop :=
  ∀ η K D : ℝ, 0 < η → 0 ≤ K → 0 ≤ D →
    ∀ (P : ℕ → Parameters) (L : ∀ i, (P19S1.X (P i) → ℝ) → ℝ),
      Tendsto (fun i => (P i).n) atTop atTop → P20S9.Interior r P η →
      (∀ᶠ i in atTop, Admissible (P i) (L i) K D) →
      Tendsto (fun i => L i (Correlation.peakB (P i))) atTop (nhds 0)

variable {r : ℕ}

theorem star_peak (h : WeightedPeak r) : P25S7.Peak r := by
  intro η hη
  exact h η (4*r+4) (4*r) hη (by positivity) (by positivity)

theorem seat_control (hr : 2 ≤ r) (h : WeightedPeak r) :
    InteriorControl r SeatBound := by
  cases r with
  | zero => omega
  | succ m =>
    exact P25S7.interior_control (P25S6.casesFor m) (P25S6.third_bound m) (star_peak h)

theorem residual_peak (h : WeightedPeak r) : P29S3.PeakSequential r := by
  intro η hη P rank hf size den _
  refine h η 2 0 hη (by norm_num) le_rfl (fun i => reduced (P i))
    (fun i => P29S3.law (P i)) (tendsto_atTop_mono size tendsto_id) ?_
    (Eventually.of_forall fun i => P29S3.law_admissible _ (hf i))
  refine Eventually.of_forall fun i => ?_
  have hs := reduced_feasible _ (hf i)
  obtain ⟨x,_,_⟩ := hs.two_states
  exact ⟨rank i,reduced_small _,(sizes _ hs).2,Parameters.A_pos _ hs x,
    by rw [reduced_p]; exact den i,(P30S3.density _ hs).2⟩

theorem trace_peak (h : WeightedPeak r) : P26S7.Peak r := by
  intro η hη u size
  obtain ⟨_,hn,hu,hw⟩ := P26S7.inputs u size
  exact star_peak h η hη (fun i => (u i).s) (fun i => (u i).law) hn hu hw

theorem trace_control (h : WeightedPeak r) : P26S5.TraceControl r :=
  P26S7.trace_control (trace_peak h)

theorem inputs (hr : 2 ≤ r) (h : WeightedPeak r)
    : Main.Final.Inputs r :=
  Main.Final.inputs_of_peak (seat_control hr h) (trace_control h) (residual_peak h)

theorem theorem1 (hr : 2 ≤ r) (h : WeightedPeak r)
    (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      ((1-s.p)^3-τ ≤ P30S3.G s ∧ P30S3.G s ≤ 2*(1-s.p)+τ) ∧
      (δ ≤ (s.q : ℝ)/s.D → Residual.result s τ) ∧
      P30S3.Mixing s ∧ Main.OrderBound s :=
  Main.Final.theorem1 (inputs hr h) τ δ hτ hδ

end
end RHM.Parts.P30S6
