import RHM.Correlation.Slice
import RHM.LowerDegrees

namespace RHM.Correlation
open Filter
noncomputable section

/-- One stage of the weighted finite estimates. All bounds are eventual;
no claim that the finite drift inputs have already been constructed is made. -/
theorem stage_zero {u v e : ℕ → ℝ} (C : ℝ)
    (hu : Tendsto u atTop (nhds 0)) (he : Tendsto e atTop (nhds 0))
    (h : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ C * Real.sqrt (u n) + e n) :
    Tendsto v atTop (nhds 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hu
  have ht := (hs.const_mul C).add he
  simp only [Real.sqrt_zero, mul_zero, zero_add] at ht
  exact squeeze_zero' (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2) ht

/-- Global, row and signed-component maximum estimates, after applying the
admissible law. The maxima must be taken before averaging. -/
theorem maximum_zero {R V row peak eV eRow ePeak : ℕ → ℝ}
    (C₀ C₁ C₂ : ℝ) (hR : Tendsto R atTop (nhds 0))
    (heV : Tendsto eV atTop (nhds 0))
    (heRow : Tendsto eRow atTop (nhds 0))
    (hePeak : Tendsto ePeak atTop (nhds 0))
    (global : ∀ᶠ n in atTop, 0 ≤ V n ∧ V n ≤ C₀ * Real.sqrt (R n) + eV n)
    (rows : ∀ᶠ n in atTop, 0 ≤ row n ∧ row n ≤ C₁ * Real.sqrt (V n) + eRow n)
    (components : ∀ᶠ n in atTop,
      0 ≤ peak n ∧ peak n ≤ C₂ * Real.sqrt (row n) + ePeak n) :
    Tendsto peak atTop (nhds 0) :=
  stage_zero C₂ (stage_zero C₁ (stage_zero C₀ hR heV global) heRow rows) hePeak components

/-- Attach the three finite stages to the actual lower-degree interior result.
The finite stages remain explicit inputs, independently of their construction. -/
theorem interior_maximum (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (State (P n).n (P n).r (P n).d → ℝ) → ℝ)
    (K D η : ℝ) (hη : 0 < η)
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A ∧ η ≤ (P n).p ∧ (P n).p ≤ 1/2)
    (hw : ∀ᶠ n in atTop, Parts.P19S1.Admissible (P n) (W n) K D)
    (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r-1)
    (V row peak eV eRow ePeak : ℕ → ℝ) (C₀ C₁ C₂ : ℝ)
    (heV : Tendsto eV atTop (nhds 0))
    (heRow : Tendsto eRow atTop (nhds 0))
    (hePeak : Tendsto ePeak atTop (nhds 0))
    (global : ∀ᶠ n in atTop, 0 ≤ V n ∧
      V n ≤ C₀ * Real.sqrt (W n (LowerDegrees.R (P n) l)) + eV n)
    (rows : ∀ᶠ n in atTop, 0 ≤ row n ∧ row n ≤ C₁ * Real.sqrt (V n) + eRow n)
    (components : ∀ᶠ n in atTop,
      0 ≤ peak n ∧ peak n ≤ C₂ * Real.sqrt (row n) + ePeak n) :
    Tendsto peak atTop (nhds 0) :=
  maximum_zero C₀ C₁ C₂ (LowerDegrees.interior r hr P W K D η hη hu hw l hl hlr)
    heV heRow hePeak global rows components

/-- Transfer an averaged off-diagonal correlation maximum to the weight
maximum, using the finite identity and its collision remainder as inputs. -/
theorem weight_zero {peak weight e : ℕ → ℝ} (C : ℝ)
    (hp : Tendsto peak atTop (nhds 0)) (he : Tendsto e atTop (nhds 0))
    (h : ∀ᶠ n in atTop, 0 ≤ weight n ∧ weight n ≤ C * peak n + e n) :
    Tendsto weight atTop (nhds 0) := by
  have ht := (hp.const_mul C).add he
  simp only [mul_zero, zero_add] at ht
  exact squeeze_zero' (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2) ht

end
end RHM.Correlation
