import RHM.Parts.P26S6
import RHM.Parts.P29S3

/-! Ticket 30-5: conditional handoff to theorem 1. The analytic controls
below are still upstream obligations, not consequences of feasibility. -/
namespace RHM.Main.Final
open Parts
noncomputable section

/-- The remaining inputs, kept separate by their upstream suppliers. -/
structure Inputs (r : ℕ) : Prop where
  interiorSeat : P26S6.InteriorControl r P26S6.SeatBound
  trace : P26S5.TraceControl r
  concentration : P29S3.Sequential r

theorem estimates {r : ℕ} (h : Inputs r) : Main.Estimates r :=
  P26S6.estimates_of_interior_trace h.interiorSeat h.trace

theorem concentration {r : ℕ} (h : Inputs r) : Residual.Concentration r :=
  P29S3.concentration h.concentration

/-- Alternative input from the peak correlation estimate in ticket 20. -/
theorem inputs_of_peak {r : ℕ}
    (interiorSeat : P26S6.InteriorControl r P26S6.SeatBound)
    (trace : P26S5.TraceControl r)
    (peak : P29S3.PeakSequential r) : Inputs r :=
  ⟨interiorSeat, trace, P29S3.sequential_of_peak peak⟩

/-- Conditional theorem 1. The common threshold is independent of the test
function, degree, and mixing accuracy. No analytic input is discharged here. -/
theorem theorem1 {r : ℕ} (h : Inputs r)
    (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      ((1-s.p)^3-τ ≤ P30S3.G s ∧ P30S3.G s ≤ 2*(1-s.p)+τ) ∧
      (δ ≤ (s.q : ℝ)/s.D → Residual.result s τ) ∧
      P30S3.Mixing s ∧ Main.OrderBound s :=
  Main.theorem1 (estimates h) (concentration h) τ δ hτ hδ

/-- Mixing and the order of the gap require only the lower-bound controls. -/
theorem consequences {r : ℕ}
    (interiorSeat : P26S6.InteriorControl r P26S6.SeatBound)
    (trace : P26S5.TraceControl r) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      P30S3.Mixing s ∧ Main.OrderBound s :=
  Main.consequences (P26S6.estimates_of_interior_trace interiorSeat trace)

end
end RHM.Main.Final
