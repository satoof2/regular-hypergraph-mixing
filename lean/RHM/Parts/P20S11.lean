import RHM.Parts.P20S10
import RHM.Parts.P30S6

namespace RHM.Parts.P20S11
open Filter P19S1

variable {r : ℕ} (hr : 2 ≤ r)

include hr

theorem weighted_peak : P30S6.WeightedPeak r := by
  intro η K D hη hK hD P L hn hu hw
  exact P20S10.weightedPeak r hr η K D hη hK hD P L hn hu hw

example : P25S7.Peak r := P30S6.star_peak (weighted_peak hr)
example : P26S7.Peak r := P30S6.trace_peak (weighted_peak hr)
example : P29S3.PeakSequential r := P30S6.residual_peak (weighted_peak hr)

example {I : Type} [Fintype I] [Nonempty I] (G : I → Patterns.Case r)
    (η K D : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (P : ℕ → Parameters) (L : ∀ i, (X (P i) → ℝ) → ℝ)
    (hn : Tendsto (fun i => (P i).n) atTop atTop) (hu : P20S9.Interior r P η)
    (hw : ∀ᶠ i in atTop, Admissible (P i) (L i) K D) :
    Tendsto (fun i => L i (Patterns.worst (P i) G)) atTop (nhds 0) :=
  P20S9.union_zero hr hη hK hD hn hu hw
    (weighted_peak hr η K D hη hK hD P L hn hu hw) G

theorem theorem1 (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      ((1-s.p)^3-τ ≤ P30S3.G s ∧ P30S3.G s ≤ 2*(1-s.p)+τ) ∧
      (δ ≤ (s.q : ℝ)/s.D → Residual.result s τ) ∧
      P30S3.Mixing s ∧ Main.OrderBound s :=
  P30S6.theorem1 hr (weighted_peak hr) τ δ hτ hδ

-- Fix the unused tolerances before choosing the threshold.
example (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      (1-s.p)^3-τ ≤ P30S3.G s ∧ P30S3.G s ≤ 2*(1-s.p)+τ := by
  obtain ⟨m,h⟩ := theorem1 hr τ 1 hτ one_pos
  exact ⟨m,fun s er hf hn => (h s er hf hn).1⟩

example : ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
    P30S3.Mixing s ∧ Main.OrderBound s := by
  obtain ⟨m,h⟩ := theorem1 hr 1 1 one_pos one_pos
  exact ⟨m,fun s er hf hn => (h s er hf hn).2.2⟩

end RHM.Parts.P20S11
