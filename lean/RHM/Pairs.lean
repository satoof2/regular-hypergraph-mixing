import RHM.Parts.P28S3
import Mathlib.Topology.Order.Basic

/-! Parent interface for the pair observables and the sparse upper bound.
The finite results and observable weights are supplied by P28S1–P28S3.
-/
namespace RHM.Pairs
open Filter

/-- The finite sparse estimate with an explicit error budget. -/
theorem sparse_upper_of_le (s : Parameters) (hs : Feasible s) {τ : ℝ}
    (hp : 2*s.p ≤ τ) :
    s.A / s.N * gap (paperKernel s) ≤ 2*(1-s.p)+τ := by
  have h := sparse_upper s hs
  linarith

/-- Along any feasible family with p tending to zero, the sparse error is
 eventually smaller than every positive tolerance. Feasibility may be eventual. -/
theorem sparse_upper_eventually {ι : Type*} {l : Filter ι}
    (s : ι → Parameters) (hs : ∀ᶠ i in l, Feasible (s i))
    (hp : Tendsto (fun i => (s i).p) l (nhds 0))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ i in l, (s i).A / (s i).N * gap (paperKernel (s i)) ≤
      2*(1-(s i).p)+τ := by
  have hsmall : ∀ᶠ i in l, (s i).p < τ/2 :=
    (tendsto_order.mp hp).2 _ (by linarith)
  filter_upwards [hs, hsmall] with i hi hpi
  exact sparse_upper_of_le (s i) hi (by linarith)

end RHM.Pairs
