import RHM.Orbit.Concrete
import RHM.Parts.P25S1

namespace RHM.Orbit

open RHM.P12S1 Classical Finset

variable {n q k r : ℕ}

set_option maxHeartbeats 800000

/-- Collect the three diagonal gradients by seat move at a fixed arrangement. -/
theorem diagonal_at_arrangement (f : State n r q → ℝ) (x : Arr n q k r) :
    (∑ U : SeatTriple k r,
      if completeArrangement (tripleEmbedding U) x then
        threeSeatEnergy (tripleEmbedding U) f x else 0) =
    ∑ t : Sym2 (Seat k r),
      (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2 := by
  let C : SeatTriple k r → Prop :=
    fun U => completeArrangement (tripleEmbedding U) x
  let P : SeatTriple k r → Sym2 (Seat k r) → Prop :=
    fun U t => t ∈ threePairs (tripleEmbedding U)
  let w : Sym2 (Seat k r) → ℝ := fun t => gradientOnArr f x t ^ 2
  have hpoint (U : SeatTriple k r) :
      (if C U then threeSeatEnergy (tripleEmbedding U) f x else 0) =
      ∑ t : Sym2 (Seat k r), if C U ∧ P U t then w t else 0 := by
    by_cases hc : C U
    · have hx : IsSimple x := by
        simpa [C, (arrangementAction (tripleEmbedding U)).one] using hc 1
      simp only [hc, true_and, if_true]
      rw [← Finset.sum_filter]
      rw [threeSeatEnergy_eq_pair_sum (tripleEmbedding U) f ⟨x, hx⟩]
      have hf : ((Finset.univ : Finset (Sym2 (Seat k r))).filter (P U)) =
          threePairs (tripleEmbedding U) := by
        ext t
        simp [P]
      rw [hf]
      apply Finset.sum_congr rfl
      intro t _
      simp [w, gradientOnArr, hx]
    · simp [hc]
  calc
    _ = ∑ U : SeatTriple k r, ∑ t : Sym2 (Seat k r),
          if C U ∧ P U t then w t else 0 := by
            apply Finset.sum_congr rfl
            intro U _
            exact hpoint U
    _ = ∑ t : Sym2 (Seat k r), (incidenceCount C P t : ℝ) * w t := by
          convert diagonal_by_incidence_count C P w using 1
          apply Finset.sum_congr rfl
          intro U _
          apply Finset.sum_congr rfl
          intro t _
          by_cases h : C U ∧ P U t <;> simp [h]
    _ = _ := rfl

/-- The global diagonal has the exact complete-third-seat count as coefficient. -/
theorem D6_eq_third_count (f : State n r q → ℝ) :
    D6Unordered (k := k) f =
      ∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2 := by
  unfold D6Unordered
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact diagonal_at_arrangement f x

/-- The T₆ lower bound with the exact complete-third-seat multiplicity. -/
theorem third_count_lower_T6 (f : State n r q → ℝ) :
    3 * (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
      (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2) ≤
      T6Unordered (k := k) f := by
  rw [← D6_eq_third_count]
  exact three_D6_le_T6Unordered f

/-- Handoff form: any lower bound for the number of complete third seats on
nonzero gradients gives a T₆ lower bound. -/
theorem third_count_lower_of_uniform (f : State n r q → ℝ) (m : ℕ)
    (hcount : ∀ x : Arr n q k r, ∀ t : Sym2 (Seat k r),
      gradientOnArr f x t ≠ 0 → m ≤ completeThirdSeatCount x t) :
    (3 * (m : ℝ)) *
      (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2) ≤ T6Unordered (k := k) f := by
  have hsum : (m : ℝ) *
      (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2) ≤
      ∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases hg : gradientOnArr f x t = 0
    · simp [hg]
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcount x t hg)) (sq_nonneg _)
  calc
    _ = 3 * ((m : ℝ) * ∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2) := by ring
    _ ≤ 3 * (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ T6Unordered (k := k) f := third_count_lower_T6 f

/-- Unnormalized mass of all squared seat gradients. Scaling both this mass
and T₆ by the number of configurations leaves the P25 ratio unchanged. -/
noncomputable def rawEnergy (f : State n r q → ℝ) : ℝ :=
  ∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r), gradientOnArr f x t ^ 2

/-- The one-seat cross term with the six origins removed. -/
noncomputable def rawT6 (f : State n r q → ℝ) : ℝ :=
  T6Unordered (k := k) f / 6

/-- The exact finite lower bound in the normalization expected by P25S1. -/
theorem half_count_le_rawT6 (f : State n r q → ℝ) :
    (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
      gradientOnArr f x t ^ 2 * (completeThirdSeatCount x t : ℝ)) / 2 ≤
      rawT6 (k := k) f := by
  have h := third_count_lower_T6 (k := k) f
  unfold rawT6
  have heq :
      (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2 * (completeThirdSeatCount x t : ℝ)) =
      ∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        (completeThirdSeatCount x t : ℝ) * gradientOnArr f x t ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [heq]
  linarith

/-- Direct input to P25S1, using raw finite sums. The common normalization
by the number of simple arrangements cancels from the ratio. -/
theorem P25_lower_of_count (f : State n r q → ℝ) (N u : ℝ)
    (hN : 0 < N) (hS : 0 < rawEnergy (k := k) f) :
    let w : (Arr n q k r × Sym2 (Seat k r)) → ℝ :=
      fun i => gradientOnArr f i.1 i.2 ^ 2
    let C : (Arr n q k r × Sym2 (Seat k r)) → ℕ :=
      fun i => completeThirdSeatCount i.1 i.2
    let a := (∑ i, w i * |(C i : ℝ) / N - u ^ 4|) / rawEnergy (k := k) f
    0 ≤ a ∧ u ^ 4 - a ≤
      2 * rawT6 (k := k) f / (N * rawEnergy (k := k) f) := by
  dsimp
  apply Parts.P25S1.lower_of_complete_count
    (fun i : Arr n q k r × Sym2 (Seat k r) => gradientOnArr f i.1 i.2 ^ 2)
    (fun i => completeThirdSeatCount i.1 i.2) hN hS
  · intro i
    exact sq_nonneg _
  · simp only [rawEnergy, Fintype.sum_prod_type]
  · simpa only [Fintype.sum_prod_type] using half_count_le_rawT6 (k := k) f

/-- An explicit finite lower bound: supply a weighted estimate for the
complete-third-seat error and the orbit argument needs no further input. -/
theorem rawT6_lower_of_count_error (f : State n r q → ℝ)
    (N u ε : ℝ) (hN : 0 < N) (hS : 0 < rawEnergy (k := k) f)
    (herror :
      (∑ x : Arr n q k r, ∑ t : Sym2 (Seat k r),
        gradientOnArr f x t ^ 2 *
          |(completeThirdSeatCount x t : ℝ) / N - u ^ 4|) /
        rawEnergy (k := k) f ≤ ε) :
    N * rawEnergy (k := k) f * (u ^ 4 - ε) / 2 ≤
      rawT6 (k := k) f := by
  have h := (P25_lower_of_count (k := k) f N u hN hS).2
  simp only [Fintype.sum_prod_type] at h
  have hratio : u ^ 4 - ε ≤
      2 * rawT6 (k := k) f / (N * rawEnergy (k := k) f) := by
    linarith
  have hprod := (le_div_iff₀ (mul_pos hN hS)).mp hratio
  nlinarith [hprod]

end RHM.Orbit
