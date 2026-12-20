import RHM.Orbit.Normalize

namespace RHM.Orbit

open RHM.P12S1 Classical Finset

variable {n q k r : ℕ}

/-- The ordered shared-seat cross term at one arrangement, for one labeled triple. -/
noncomputable def crossAt (ι : ThreeSeats k r) (f : State n r q → ℝ)
    (x : Arr n q k r) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then
      gradientOnArr f x s(ι a, ι b) * gradientOnArr f x s(ι a, ι c) else 0

/-- P24S1's cross term is the sum of actual seat cross terms at six origins. -/
theorem orbit_cross_eq (ι : ThreeSeats k r) (x : Arr n q k r)
    (hc : completeArrangement ι x) (f : State n r q → ℝ) :
    Parts.P24S1.crossSeat (fun σ => f (orbitFamily ι x hc σ)) =
      ∑ σ : Six, crossAt ι f ((arrangementAction ι).run x σ) := by
  unfold Parts.P24S1.crossSeat crossAt
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [if_pos h, if_pos h]
    rw [gradient_eq_local_at ι x hc f σ a b,
      gradient_eq_local_at ι x hc f σ a c]
    simp [gradientOnArr, hc σ]
  · simp [h]

/-- Moving the origin makes six identical global copies of the concrete cross. -/
theorem total_orbit_cross_eq_six (ι : ThreeSeats k r)
    (f : State n r q → ℝ) :
    completeOrbitCross ι f =
      6 * ∑ x : Arr n q k r,
        if completeArrangement ι x then crossAt ι f x else 0 := by
  unfold completeOrbitCross
  have hpoint (x : Arr n q k r) :
      (if hc : completeArrangement ι x then
        Parts.P24S1.crossSeat (fun σ => f (orbitFamily ι x hc σ)) else 0) =
      if completeArrangement ι x then
        ∑ σ : Six, crossAt ι f ((arrangementAction ι).run x σ) else 0 := by
    split
    · rename_i hc
      exact orbit_cross_eq ι x hc f
    · simp
  simp_rw [hpoint]
  exact complete_six_origin_sum (arrangementAction ι) IsSimple (crossAt ι f)

/-- Remove the six origins from the unordered-triple T₆ sum. -/
theorem rawT6_eq_unordered_cross (f : State n r q → ℝ) :
    rawT6 (k := k) f =
      ∑ U : SeatTriple k r, ∑ x : Arr n q k r,
        if completeArrangement (tripleEmbedding U) x then
          crossAt (tripleEmbedding U) f x else 0 := by
  unfold rawT6 T6Unordered
  simp_rw [total_orbit_cross_eq_six]
  rw [← Finset.mul_sum]
  ring

end RHM.Orbit
