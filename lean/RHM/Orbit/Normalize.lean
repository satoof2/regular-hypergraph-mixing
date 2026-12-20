import RHM.Orbit.Counts

namespace RHM.Orbit

open RHM.P12S1 Classical Finset

variable {n q k r : ℕ}

/-- The raw squared-gradient sum is the sum over simple arrangements. -/
theorem rawEnergy_eq_simple_sum (f : State n r q → ℝ) :
    rawEnergy (k := k) f =
      ∑ x : SimpleArr n q k r, ∑ t : Sym2 (Seat k r),
        RHM.Seats.gradient f t x ^ 2 := by
  unfold rawEnergy
  let s : Finset (Arr n q k r) := Finset.univ.filter IsSimple
  have hzero (x : Arr n q k r) (hx : ¬ IsSimple x) :
      (∑ t : Sym2 (Seat k r), gradientOnArr f x t ^ 2) = 0 := by
    simp [gradientOnArr, hx]
  calc
    (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
      gradientOnArr f x t ^ 2) =
      ∑ x ∈ s, ∑ t : Sym2 (Seat k r), gradientOnArr f x t ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : IsSimple x <;> simp [s, hx, hzero x]
    _ = ∑ x : SimpleArr n q k r,
          ∑ t : Sym2 (Seat k r), gradientOnArr f x.1 t ^ 2 := by
        exact Finset.sum_subtype s (by intro x; simp [s]) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro t _
      simp [gradientOnArr, x.2]

/-- On the nonempty configuration branch, raw energy is the number of
configurations times the mean energy `Seats.S`. -/
theorem rawEnergy_eq_card_mul_S (f : State n r q → ℝ)
    (hcard : 0 < Fintype.card (SimpleArr n q k r)) :
    rawEnergy (k := k) f =
      (Fintype.card (SimpleArr n q k r) : ℝ) * RHM.Seats.S (k := k) f := by
  rw [rawEnergy_eq_simple_sum]
  unfold RHM.Seats.S RHM.mean
  have hc : (Fintype.card (SimpleArr n q k r) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hcard
  field_simp

/-- Mean complete-orbit cross term on the simple-arrangement space. -/
noncomputable def meanT6 (f : State n r q → ℝ) : ℝ :=
  rawT6 (k := k) f / Fintype.card (SimpleArr n q k r)

/-- The finite `NS(u⁴−ε)/2` bound after converting raw energy to `Seats.S`. -/
theorem meanT6_lower_of_count_error (f : State n r q → ℝ)
    (N u ε : ℝ) (hN : 0 < N)
    (hcard : 0 < Fintype.card (SimpleArr n q k r))
    (hS : 0 < RHM.Seats.S (k := k) f)
    (herror :
      (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2 *
          |(completeThirdSeatCount x t : ℝ) / N - u ^ 4|) /
        rawEnergy (k := k) f ≤ ε) :
    N * RHM.Seats.S (k := k) f * (u ^ 4 - ε) / 2 ≤
      meanT6 (k := k) f := by
  have hcardR : (0 : ℝ) < Fintype.card (SimpleArr n q k r) := by
    exact_mod_cast hcard
  have hrawS : 0 < rawEnergy (k := k) f := by
    rw [rawEnergy_eq_card_mul_S f hcard]
    exact mul_pos hcardR hS
  have hraw := rawT6_lower_of_count_error (k := k) f N u ε hN hrawS herror
  rw [rawEnergy_eq_card_mul_S f hcard] at hraw
  unfold meanT6
  calc
    N * RHM.Seats.S (k := k) f * (u ^ 4 - ε) / 2 =
        (N * ((Fintype.card (SimpleArr n q k r) : ℝ) *
          RHM.Seats.S (k := k) f) * (u ^ 4 - ε) / 2) /
          Fintype.card (SimpleArr n q k r) := by
            field_simp
            ring
    _ ≤ rawT6 (k := k) f / Fintype.card (SimpleArr n q k r) :=
      div_le_div_of_nonneg_right hraw hcardR.le

end RHM.Orbit
