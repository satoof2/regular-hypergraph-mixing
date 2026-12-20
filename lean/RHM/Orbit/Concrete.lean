import RHM.Orbit.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

namespace RHM.Orbit

open RHM.P12S1 RHM.P12S2 Equiv
open Classical

variable {n q k r : ℕ}

/-- The three labeled seats embedded in the seat type. -/
abbrev ThreeSeats (k r : ℕ) := Fin 3 ↪ Seat k r

/-- An unordered set of three distinct actual seats. -/
abbrev SeatTriple (k r : ℕ) := {U : Finset (Seat k r) // U.card = 3}

/-- Choose one labeling of each unordered triple. -/
noncomputable def tripleEmbedding (U : SeatTriple k r) : ThreeSeats k r :=
  (Finset.equivFinOfCardEq U.property).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun a => a ∈ U.1))

theorem tripleEmbedding_range (U : SeatTriple k r) :
    Finset.univ.image (tripleEmbedding U) = U.1 := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ((Finset.equivFinOfCardEq U.property).symm i).property
  · intro ha
    let e := (Finset.equivFinOfCardEq U.property).symm
    refine Finset.mem_image.mpr ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
    simp [tripleEmbedding, e]

/-- Extend a permutation of three seats by the identity elsewhere. -/
noncomputable def seatPermutation (ι : ThreeSeats k r) : Six →* Perm (Seat k r) :=
  Perm.viaEmbeddingHom ι

theorem seatPermutation_swap (ι : ThreeSeats k r) (i j : Fin 3) :
    seatPermutation ι (Equiv.swap i j) = Equiv.swap (ι i) (ι j) := by
  apply Equiv.ext
  intro x
  change (Perm.viaEmbedding (Equiv.swap i j) ι) x = Equiv.swap (ι i) (ι j) x
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨h, rfl⟩ := hx
    rw [Perm.viaEmbedding_apply]
    by_cases hi : h = i
    · subst h
      simp
    · by_cases hj : h = j
      · subst h
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj,
            Equiv.swap_apply_of_ne_of_ne (fun he => hi (ι.injective he))
              (fun he => hj (ι.injective he))]
  · rw [Perm.viaEmbedding_apply_of_not_mem _ _ _ hx]
    symm
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact hx ⟨i, h.symm⟩
    · intro h; exact hx ⟨j, h.symm⟩

/-- Actual token arrangement obtained by permuting the three seats. -/
noncomputable def arrangementAction (ι : ThreeSeats k r) :
    SixAction (Arr n q k r) where
  run x σ := x.trans (seatPermutation ι σ⁻¹)
  one x := by
    apply Equiv.ext
    intro a
    simp [seatPermutation]
  mul x σ τ := by
    apply Equiv.ext
    intro a
    simp [seatPermutation, Equiv.trans_apply, mul_inv_rev, Equiv.Perm.mul_apply]

theorem arrangementAction_swap (ι : ThreeSeats k r) (x : Arr n q k r)
    (i j : Fin 3) :
    (arrangementAction ι).run x (Equiv.swap i j) =
      swapArr s(ι i, ι j) x := by
  simp [arrangementAction, swapArr, seatSwap_mk, seatPermutation_swap,
    Equiv.symm_swap]

/-- On a simple output, the inactive branch has zero family difference. -/
theorem gradient_of_simple_output (f : State n r q → ℝ)
    (x : SimpleArr n q k r) (t : Sym2 (Seat k r))
    (hout : IsSimple (swapArr t x.1)) :
    RHM.Seats.gradient f t x =
      f (family x.1 x.2) - f (family (swapArr t x.1) hout) := by
  by_cases hactive : P12S2.Active t x
  · simp [RHM.Seats.gradient, P12S2.grad, hactive,
      P12S2.act_of_simple hout]
  · have heq : family (swapArr t x.1) hout = family x.1 x.2 := by
      by_contra hne
      exact hactive ⟨hout, hne⟩
    simp [RHM.Seats.gradient, P12S2.grad, hactive, heq]

/-- All six seat permutations of the actual arrangement are simple. -/
def completeArrangement (ι : ThreeSeats k r) (x : Arr n q k r) : Prop :=
  Complete (arrangementAction ι) IsSimple x

/-- The state represented by one member of a complete orbit. -/
noncomputable def orbitFamily (ι : ThreeSeats k r) (x : Arr n q k r)
    (hc : completeArrangement ι x) (σ : Six) : State n r q :=
  family ((arrangementAction ι).run x σ) (hc σ)

/-- On a complete orbit the concrete seat gradient is the P24S1 gradient. -/
theorem gradient_eq_local (ι : ThreeSeats k r) (x : SimpleArr n q k r)
    (hc : completeArrangement ι x.1) (f : State n r q → ℝ)
    (i j : Fin 3) :
    RHM.Seats.gradient f s(ι i, ι j) x =
      Parts.P24S1.grad (fun σ => f (orbitFamily ι x.1 hc σ)) (Equiv.swap i j) 1 := by
  have hout : IsSimple (swapArr s(ι i, ι j) x.1) := by
    rw [← arrangementAction_swap]
    exact hc (Equiv.swap i j)
  rw [gradient_of_simple_output f x s(ι i, ι j) hout]
  simp [Parts.P24S1.grad, orbitFamily, arrangementAction_swap,
    (arrangementAction ι).one]

/-- The gradient identification at each of the six origins. -/
theorem gradient_eq_local_at (ι : ThreeSeats k r) (x : Arr n q k r)
    (hc : completeArrangement ι x) (f : State n r q → ℝ)
    (σ : Six) (i j : Fin 3) :
    Parts.P24S1.grad (fun τ => f (orbitFamily ι x hc τ)) (Equiv.swap i j) σ =
      RHM.Seats.gradient f s(ι i, ι j)
        ⟨(arrangementAction ι).run x σ, hc σ⟩ := by
  let y := (arrangementAction ι).run x σ
  have hout : IsSimple (swapArr s(ι i, ι j) y) := by
    rw [← arrangementAction_swap]
    rw [(arrangementAction ι).mul]
    exact hc (σ * Equiv.swap i j)
  rw [gradient_of_simple_output f ⟨y, hc σ⟩ s(ι i, ι j) hout]
  simp only [Parts.P24S1.grad, one_mul, orbitFamily]
  have heq : (arrangementAction ι).run x (σ * Equiv.swap i j) =
      swapArr s(ι i, ι j) y := by
    rw [← (arrangementAction ι).mul, arrangementAction_swap]
  simp only [heq, y]

/-- The three transpositions, viewed as unordered pairs of actual seats. -/
def seatMove (ι : ThreeSeats k r) (t : Six) : Sym2 (Seat k r) :=
  if t = Equiv.swap (0 : Fin 3) 1 then s(ι 0, ι 1)
  else if t = Equiv.swap (0 : Fin 3) 2 then s(ι 0, ι 2)
  else s(ι 1, ι 2)

theorem seatMove_injective_on_transp (ι : ThreeSeats k r) :
    Set.InjOn (seatMove ι) (↑Parts.P24S1.transp : Set Six) := by
  intro t ht s hs h
  change t ∈ Parts.P24S1.transp at ht
  change s ∈ Parts.P24S1.transp at hs
  simp only [Parts.P24S1.transp, Finset.mem_insert,
    Finset.mem_singleton] at ht hs
  rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
  all_goals simp (config := {decide := true})
    [seatMove, Sym2.eq_iff, ι.injective.eq_iff] at h ⊢

theorem gradient_eq_local_at_transp (ι : ThreeSeats k r) (x : Arr n q k r)
    (hc : completeArrangement ι x) (f : State n r q → ℝ)
    (σ t : Six) (ht : t ∈ Parts.P24S1.transp) :
    Parts.P24S1.grad (fun τ => f (orbitFamily ι x hc τ)) t σ =
      RHM.Seats.gradient f (seatMove ι t)
        ⟨(arrangementAction ι).run x σ, hc σ⟩ := by
  simp only [Parts.P24S1.transp, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h
  · subst t
    simpa [seatMove] using gradient_eq_local_at ι x hc f σ 0 1
  · subst t
    simpa [seatMove] using gradient_eq_local_at ι x hc f σ 0 2
  · subst t
    simpa [seatMove] using gradient_eq_local_at ι x hc f σ 1 2

/-- The six-point energy is the concrete sum of the three seat gradients at all origins. -/
theorem orbit_energy_eq (ι : ThreeSeats k r) (x : Arr n q k r)
    (hc : completeArrangement ι x) (f : State n r q → ℝ) :
    Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) =
      ∑ σ : Six, ∑ t ∈ Parts.P24S1.transp,
        RHM.Seats.gradient f (seatMove ι t)
          ⟨(arrangementAction ι).run x σ, hc σ⟩ ^ 2 := by
  unfold Parts.P24S1.energy
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro t ht
  rw [gradient_eq_local_at_transp ι x hc f σ t ht]

/-- The three concrete squared gradients at one arrangement. -/
noncomputable def threeSeatEnergy (ι : ThreeSeats k r)
    (f : State n r q → ℝ) (x : Arr n q k r) : ℝ :=
  if h : IsSimple x then
    ∑ t ∈ Parts.P24S1.transp,
      RHM.Seats.gradient f (seatMove ι t) ⟨x, h⟩ ^ 2
  else 0

/-- The three unordered seat pairs occurring inside one labeled triple. -/
def threePairs (ι : ThreeSeats k r) : Finset (Sym2 (Seat k r)) :=
  Parts.P24S1.transp.image (seatMove ι)

theorem threeSeatEnergy_eq_pair_sum (ι : ThreeSeats k r)
    (f : State n r q → ℝ) (x : SimpleArr n q k r) :
    threeSeatEnergy ι f x.1 =
      ∑ t ∈ threePairs ι, RHM.Seats.gradient f t x ^ 2 := by
  simp only [threeSeatEnergy, dif_pos x.2, threePairs]
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact seatMove_injective_on_transp ι ha hb hab

/-- After summing over configurations, the six origins give six identical
copies of the concrete three-seat energy. -/
theorem total_orbit_energy_eq_six (ι : ThreeSeats k r)
    (f : State n r q → ℝ) :
    (∑ x : Arr n q k r, if hc : completeArrangement ι x then
      Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) else 0) =
    6 * ∑ x : Arr n q k r,
      if completeArrangement ι x then threeSeatEnergy ι f x else 0 := by
  have hpoint (x : Arr n q k r) :
      (if hc : completeArrangement ι x then
        Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) else 0) =
      if completeArrangement ι x then
        ∑ σ : Six, threeSeatEnergy ι f ((arrangementAction ι).run x σ) else 0 := by
    split
    · rename_i hc
      rw [orbit_energy_eq ι x hc f]
      congr 1
      funext σ
      simp [threeSeatEnergy, hc σ]
    · simp
  simp_rw [hpoint]
  exact complete_six_origin_sum (arrangementAction ι) IsSimple (threeSeatEnergy ι f)

/-- The complete-orbit cross term for one labeled triple of seats. -/
noncomputable def completeOrbitCross (ι : ThreeSeats k r)
    (f : State n r q → ℝ) : ℝ :=
  ∑ x : Arr n q k r, if hc : completeArrangement ι x then
    Parts.P24S1.crossSeat (fun σ => f (orbitFamily ι x hc σ)) else 0

/-- Concrete T₆ lower bound for a fixed labeled triple: the factor three is
six origins times the local half-energy bound. -/
theorem three_energy_le_completeOrbitCross (ι : ThreeSeats k r)
    (f : State n r q → ℝ) :
    3 * (∑ x : Arr n q k r,
      if completeArrangement ι x then threeSeatEnergy ι f x else 0) ≤
      completeOrbitCross ι f := by
  have hlocal :
      (∑ x : Arr n q k r, if hc : completeArrangement ι x then
        Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) / 2 else 0) ≤
      completeOrbitCross ι f := by
    unfold completeOrbitCross
    apply Finset.sum_le_sum
    intro x _
    split
    · exact Parts.P24S1.half_energy_le_crossSeat _
    · exact le_refl _
  have henergy := total_orbit_energy_eq_six ι f
  have hhalf :
      (∑ x : Arr n q k r, if hc : completeArrangement ι x then
        Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) / 2 else 0) =
      3 * (∑ x : Arr n q k r,
        if completeArrangement ι x then threeSeatEnergy ι f x else 0) := by
    have heq :
        (∑ x : Arr n q k r, if hc : completeArrangement ι x then
          Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) / 2 else 0) =
        (∑ x : Arr n q k r, if hc : completeArrangement ι x then
          Parts.P24S1.energy (fun σ => f (orbitFamily ι x hc σ)) else 0) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp
    rw [heq, henergy]
    ring
  rw [hhalf] at hlocal
  exact hlocal

/-- The cross term summed once over each unordered set of three seats. -/
noncomputable def T6Unordered (f : State n r q → ℝ) : ℝ :=
  ∑ U : SeatTriple k r, completeOrbitCross (tripleEmbedding U) f

/-- The corresponding concrete diagonal energy, before collecting copies by move. -/
noncomputable def D6Unordered (f : State n r q → ℝ) : ℝ :=
  ∑ U : SeatTriple k r, ∑ x : Arr n q k r,
    if completeArrangement (tripleEmbedding U) x then
      threeSeatEnergy (tripleEmbedding U) f x else 0

/-- P24S1 summed over unordered triples, with each triple represented once. -/
theorem three_D6_le_T6Unordered (f : State n r q → ℝ) :
    3 * D6Unordered (k := k) f ≤ T6Unordered (k := k) f := by
  unfold D6Unordered T6Unordered
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U _
  exact three_energy_le_completeOrbitCross (tripleEmbedding U) f

/-- The gradient extended by zero to nonsimple arrangements. -/
noncomputable def gradientOnArr (f : State n r q → ℝ)
    (x : Arr n q k r) (t : Sym2 (Seat k r)) : ℝ :=
  if h : IsSimple x then RHM.Seats.gradient f t ⟨x, h⟩ else 0

/-- Complete unordered triples in which the given seat move is one of the
three transpositions. This is the exact third-seat multiplicity. -/
noncomputable def completeThirdSeatCount (x : Arr n q k r)
    (t : Sym2 (Seat k r)) : ℕ :=
  incidenceCount
    (fun U : SeatTriple k r => completeArrangement (tripleEmbedding U) x)
    (fun U s => s ∈ threePairs (tripleEmbedding U)) t

theorem completeArrangement_run_iff (ι : ThreeSeats k r)
    (x : Arr n q k r) (σ : Six) :
    completeArrangement ι ((arrangementAction ι).run x σ) ↔
      completeArrangement ι x :=
  complete_run_iff (arrangementAction ι) IsSimple x σ

/-- The six global origins agree after restricting to simple complete arrangements. -/
theorem completeArrangement_origin_sum (ι : ThreeSeats k r) (σ : Six)
    (g : Arr n q k r → ℝ) :
    (∑ x : Arr n q k r,
      if completeArrangement ι x then g ((arrangementAction ι).run x σ) else 0) =
    ∑ x : Arr n q k r, if completeArrangement ι x then g x else 0 :=
  complete_origin_sum_eq (arrangementAction ι) IsSimple σ g

end RHM.Orbit
