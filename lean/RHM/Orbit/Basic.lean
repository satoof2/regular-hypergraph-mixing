import RHM.Parts.P24S1
import RHM.Seats

/-! Complete three-seat orbits and their finite counting identities. -/
namespace RHM.Orbit

open Equiv Finset RHM.Parts.P24S1
open Classical

abbrev Six := Equiv.Perm (Fin 3)

/-- A right action of the six labeled permutations on configurations. -/
structure SixAction (Ω : Type*) where
  run : Ω → Six → Ω
  one : ∀ x, run x 1 = x
  mul : ∀ x σ τ, run (run x σ) τ = run x (σ * τ)

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- All six images of a configuration pass the required simplicity test. -/
def Complete (A : SixAction Ω) (simple : Ω → Prop) (x : Ω) : Prop :=
  ∀ σ : Six, simple (A.run x σ)

/-- Completeness is invariant under moving the origin within the orbit. -/
theorem complete_run_iff (A : SixAction Ω) (simple : Ω → Prop) (x : Ω) (τ : Six) :
    Complete A simple (A.run x τ) ↔ Complete A simple x := by
  constructor
  · intro h σ
    have hh := h (τ⁻¹ * σ)
    simpa [Complete, A.mul, ← mul_assoc] using hh
  · intro h σ
    simpa [Complete, A.mul] using h (τ * σ)

/-- A sum over the six origins does not depend on the chosen starting permutation. -/
theorem six_origins_eq (A : SixAction Ω) (x : Ω) (τ : Six) (g : Ω → ℝ) :
    (∑ σ : Six, g (A.run (A.run x τ) σ)) = ∑ σ : Six, g (A.run x σ) := by
  simp_rw [A.mul]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Six => g (A.run x σ))

/-- Moving every configuration by a fixed permutation is a bijection. -/
def originEquiv (A : SixAction Ω) (τ : Six) : Ω ≃ Ω where
  toFun x := A.run x τ
  invFun x := A.run x τ⁻¹
  left_inv x := by
    change A.run (A.run x τ) τ⁻¹ = x
    rw [A.mul, mul_inv_cancel, A.one]
  right_inv x := by
    change A.run (A.run x τ⁻¹) τ = x
    rw [A.mul, inv_mul_cancel, A.one]

/-- The sum over all origins is invariant under a fixed seat permutation. -/
theorem origin_sum_eq (A : SixAction Ω) (τ : Six) (g : Ω → ℝ) :
    (∑ x : Ω, g (A.run x τ)) = ∑ x : Ω, g x := by
  exact Equiv.sum_comp (originEquiv A τ) g

/-- The same change of variables restricted to complete orbits. -/
theorem complete_origin_sum_eq (A : SixAction Ω) (simple : Ω → Prop)
    (τ : Six) (g : Ω → ℝ) :
    (∑ x : Ω, if Complete A simple x then g (A.run x τ) else 0) =
    ∑ x : Ω, if Complete A simple x then g x else 0 := by
  let h : Ω → ℝ := fun x => if Complete A simple x then g x else 0
  have heq : ∀ x, h (A.run x τ) = if Complete A simple x then g (A.run x τ) else 0 := by
    intro x
    simp only [h, complete_run_iff]
  simp_rw [← heq]
  exact origin_sum_eq A τ h

/-- Summing the six origins over complete configurations gives six copies of
the original sum. This is the change of variables used before diagonal counting. -/
theorem complete_six_origin_sum (A : SixAction Ω) (simple : Ω → Prop)
    (g : Ω → ℝ) :
    (∑ x : Ω, if Complete A simple x then
      ∑ σ : Six, g (A.run x σ) else 0) =
      6 * ∑ x : Ω, if Complete A simple x then g x else 0 := by
  have hpoint (x : Ω) :
      (if Complete A simple x then ∑ σ : Six, g (A.run x σ) else 0) =
      ∑ σ : Six, if Complete A simple x then g (A.run x σ) else 0 := by
    split <;> simp [*]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  simp_rw [complete_origin_sum_eq A simple]
  norm_num [Fintype.card_perm, Fintype.card_fin, Nat.factorial]

/-- Apply the P24S1 inequality to every complete three-seat orbit. -/
theorem sum_half_energy_le_crossSeat (A : ι → SixAction Ω)
    (simple : ι → Ω → Prop) (f : Ω → ℝ) :
    (∑ U : ι, ∑ x : Ω, if Complete (A U) (simple U) x then
      energy (fun σ => f ((A U).run x σ)) / 2 else 0) ≤
    ∑ U : ι, ∑ x : Ω, if Complete (A U) (simple U) x then
      crossSeat (fun σ => f ((A U).run x σ)) else 0 := by
  apply Finset.sum_le_sum
  intro U _
  apply Finset.sum_le_sum
  intro x _
  split
  · exact half_energy_le_crossSeat _
  · exact le_refl _

/-- A triple containing the union of two moves is fixed by that union. -/
theorem triple_unique_of_union {α : Type*} [DecidableEq α]
    {t s U V : Finset α} (hcard : (t ∪ s).card = 3)
    (hU : U.card = 3) (hV : V.card = 3)
    (htU : t ⊆ U) (hsU : s ⊆ U) (htV : t ⊆ V) (hsV : s ⊆ V) : U = V := by
  have hsubU : t ∪ s ⊆ U := Finset.union_subset htU hsU
  have hsubV : t ∪ s ⊆ V := Finset.union_subset htV hsV
  have heqU : t ∪ s = U := Finset.eq_of_subset_of_card_le hsubU (by omega)
  have heqV : t ∪ s = V := Finset.eq_of_subset_of_card_le hsubV (by omega)
  exact heqU.symm.trans heqV

/-- The number of complete triples containing a fixed move. -/
noncomputable def completeThirdCount {α : Type*} [DecidableEq α] [Fintype α]
    (complete : {U : Finset α // U.card = 3} → Prop) (t : Finset α) : ℕ :=
  ((Finset.univ : Finset {U : Finset α // U.card = 3}).filter
    (fun U => complete U ∧ t ⊆ U.1)).card

/-- Interchange the triple and move sums. Each diagonal gradient has exactly
`completeThirdCount` copies, one for each complete third seat. -/
theorem diagonal_by_third_count {α β : Type*} [DecidableEq α] [Fintype α]
    [Fintype β] (complete : {U : Finset α // U.card = 3} → Prop) (support : β → Finset α)
    (weight : β → ℝ) :
    (∑ U : {U : Finset α // U.card = 3}, ∑ t : β,
      if complete U ∧ support t ⊆ U.1 then weight t else 0) =
    ∑ t : β, (completeThirdCount complete (support t) : ℝ) * weight t := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- General finite incidence version: each move is weighted by the number of
complete triples in which it occurs. -/
noncomputable def incidenceCount {I T : Type*} [Fintype I]
    (complete : I → Prop) (contains : I → T → Prop) (t : T) : ℕ :=
  ((Finset.univ : Finset I).filter (fun U => complete U ∧ contains U t)).card

theorem diagonal_by_incidence_count {I T : Type*} [Fintype I] [Fintype T]
    (complete : I → Prop) (contains : I → T → Prop) (weight : T → ℝ) :
    (∑ U : I, ∑ t : T, if complete U ∧ contains U t then weight t else 0) =
      ∑ t : T, (incidenceCount complete contains t : ℝ) * weight t := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The local six-point inequality gives a lower bound with the exact number
of complete third seats once the orbit energy is identified with the move sum. -/
theorem T6_lower_of_diagonal_identity {α β : Type*} [DecidableEq α] [Fintype α]
    [Fintype β] (A : {U : Finset α // U.card = 3} → SixAction Ω)
    (simple : {U : Finset α // U.card = 3} → Ω → Prop)
    (f : Ω → ℝ) (support : β → Finset α) (weight : Ω → β → ℝ)
    (hdiagonal :
      (∑ U : {U : Finset α // U.card = 3}, ∑ x : Ω,
        if Complete (A U) (simple U) x then
          energy (fun σ => f ((A U).run x σ)) else 0) =
      ∑ x : Ω, ∑ t : β,
        (completeThirdCount (fun U => Complete (A U) (simple U) x)
          (support t) : ℝ) * weight x t) :
    (∑ x : Ω, ∑ t : β,
      (completeThirdCount (fun U => Complete (A U) (simple U) x)
        (support t) : ℝ) * weight x t) / 2 ≤
    ∑ U : {U : Finset α // U.card = 3}, ∑ x : Ω,
      if Complete (A U) (simple U) x then
        crossSeat (fun σ => f ((A U).run x σ)) else 0 := by
  have h := sum_half_energy_le_crossSeat A simple f
  rw [← hdiagonal]
  convert h using 1
  simp only [div_eq_mul_inv, Finset.sum_mul, ite_mul, zero_mul]

end RHM.Orbit
