import RHM.Parts.P25S2

namespace RHM.ThirdSeat

/-- Common normalized error for both density regimes. -/
def error (a b : ℝ) : ℝ := 4 * (a + b)

theorem error_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ error a b := by unfold error; positivity

/-- D = NS. The lower count, including the orbit correspondence and pattern
coefficient correction, is an explicit obligation of the producer. -/
theorem seat {D u T Z A B : ℝ} (hD : 0 < D) (hu : 1/2 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (lower : D * (u^4 - A) ≤ 2*T)
    (upper : T ≤ u^2*Z + 2*B) :
    u^2 - error A (4*B/D) ≤ 2*Z/D := by
  apply RHM.seat_lower_of_two_counts (T := 2*T/D) hu ha
    (div_nonneg (by positivity) hD.le)
  · exact (le_div_iff₀ hD).mpr (by nlinarith [lower])
  · rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [upper]) hD.le

/-- Good may encode positive energy and the small-J restriction.
The common budgets a,b do not depend on the test function. -/
theorem uniform {ι : Type*} (Good : ι → Prop) (u D T Z B : ι → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : ∀ i, Good i → 0 < D i)
    (hu : ∀ i, Good i → 1/2 ≤ u i)
    (lower : ∀ i, Good i → D i * ((u i)^4 - a) ≤ 2*T i)
    (upper : ∀ i, Good i → T i ≤ (u i)^2*Z i + 2*B i)
    (hB : ∀ i, Good i → 0 ≤ B i)
    (budget : ∀ i, Good i → 4*B i / D i ≤ b) :
    0 ≤ error a b ∧ ∀ i, Good i →
      (u i)^2 - error a b ≤ 2*Z i/D i := by
  refine ⟨error_nonneg ha hb, fun i hi => ?_⟩
  have h := seat (hD i hi) (hu i hi) ha (hB i hi) (lower i hi) (upper i hi)
  have he := budget i hi
  unfold error at *
  linarith

/-- Splitting a prescribed tolerance equally between the two count errors. -/
theorem error_le {a b τ : ℝ} (ha : a ≤ τ/8) (hb : b ≤ τ/8) :
    error a b ≤ τ := by unfold error; linarith

end RHM.ThirdSeat
