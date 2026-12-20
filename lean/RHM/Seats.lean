import RHM.Chain
import RHM.Parts.P12S1
import RHM.Parts.P12S2
import RHM.Seats.Swap

/-! Labeled seats and the normalizations of `main.tex`, L135–161. -/
namespace RHM.Seats

open RHM P12S1 P12S2 Finset
open Classical

variable {n q k r : ℕ}

abbrev Configuration := SimpleArr n q k r
abbrev SeatIndex := Seat k r
abbrev SeatPair := Sym2 (SeatIndex (k := k) (r := r))

noncomputable def gradient (f : State n r q → ℝ)
    (t : SeatPair (k := k) (r := r))
    (x : Configuration (n := n) (q := q) (k := k) (r := r)) : ℝ :=
  P12S2.grad P12S2.act P12S2.Active (fun y => f (family y.1 y.2)) t x

noncomputable def L (f : State n r q → ℝ)
    (x : Configuration (n := n) (q := q) (k := k) (r := r)) : ℝ :=
  ∑ t : SeatPair (k := k) (r := r), gradient f t x

noncomputable def S (f : State n r q → ℝ) : ℝ :=
  mean (fun x : Configuration (n := n) (q := q) (k := k) (r := r) =>
    ∑ t : SeatPair (k := k) (r := r), gradient f t x ^ 2)

theorem S_eq_two_inner_L (f : State n r q → ℝ) :
    S (k := k) f = 2 * inner (fun x : Configuration (n := n) (q := q) (k := k) (r := r) =>
      f (family x.1 x.2)) (L (k := k) f) := by
  simpa only [S, L, gradient, P12S2.energy, P12S2.moveLap] using
    P12S2.seat_energy_eq_two_inner (k := k) f

/-- The seat vector has zero diagonal because a diagonal transposition is inactive. -/
noncomputable def u (f : State n r q → ℝ) (x : Configuration (n := n) (q := q) (k := k) (r := r))
    (a b : SeatIndex (k := k) (r := r)) : ℝ := gradient f s(a, b) x

noncomputable def z (f : State n r q → ℝ) (x : Configuration (n := n) (q := q) (k := k) (r := r))
    (a : SeatIndex (k := k) (r := r)) : ℝ := ∑ b, u f x a b

noncomputable def Z₀ (f : State n r q → ℝ) : ℝ :=
  mean (fun x : Configuration (n := n) (q := q) (k := k) (r := r) => ∑ a, z f x a ^ 2)

/-- The two seats underlying an unordered transposition. -/
def endpoints (t : SeatPair (k := k) (r := r)) : Finset (SeatIndex (k := k) (r := r)) :=
  Sym2.lift ⟨fun a b => {a, b}, fun a b => by simpa only using (Finset.pair_comm a b)⟩ t

def blocks (t : SeatPair (k := k) (r := r)) : Finset (Fin k) :=
  (endpoints t).image Prod.fst

/-- The moves retained by the unit-rate restricted Laplacian. -/
def eligible (x : Configuration (n := n) (q := q) (k := k) (r := r))
    (t s : SeatPair (k := k) (r := r)) : Prop :=
  P12S2.Active t x ∧ P12S2.Active s x ∧ Disjoint (blocks t) (blocks s) ∧
    P12S2.Active t (P12S2.act s x)

/-- The signed exceptional pair in the square expansion. -/
def badPair (x : Configuration (n := n) (q := q) (k := k) (r := r))
    (t s : SeatPair (k := k) (r := r)) : Prop :=
  P12S2.Active t x ∧ P12S2.Active s x ∧ Disjoint (endpoints t) (endpoints s) ∧
    ¬ Disjoint (blocks t) (blocks s) ∧
    ¬ P12S1.IsSimple (P12S2.swapArr s (P12S2.swapArr t x.1))

/-- `L_t` uses unit rate, and is defined on the active domain without renormalizing its mass. -/
noncomputable def L_t
    (eligible : Configuration (n := n) (q := q) (k := k) (r := r) →
      SeatPair (k := k) (r := r) → Prop)
    (v : Configuration (n := n) (q := q) (k := k) (r := r) → ℝ)
    (x : Configuration (n := n) (q := q) (k := k) (r := r)) : ℝ :=
  ∑ s : SeatPair (k := k) (r := r), if eligible x s then v x - v (P12S2.act s x) else 0

/-- Ordered active pairs on disjoint seats, sharing a block, whose simultaneous swap is not simple. -/
noncomputable def M (f : State n r q → ℝ) : ℝ :=
  mean (fun x : Configuration (n := n) (q := q) (k := k) (r := r) =>
    ∑ t : SeatPair (k := k) (r := r), ∑ s : SeatPair (k := k) (r := r),
      if badPair x t s then gradient f t x * gradient f s x else 0)

noncomputable def J (N : ℝ) (f : State n r q → ℝ)
    (_hN : 0 < N) (_hS : 0 < S (k := k) f) : ℝ :=
  mean (fun x : Configuration (n := n) (q := q) (k := k) (r := r) =>
    ∑ t : SeatPair (k := k) (r := r),
      gradient f t x * L_t (fun y s => eligible y t s) (gradient f t) x) /
        (N * S (k := k) f)

/-- Squared-gradient law on the positive-energy branch. -/
noncomputable def E_star (f : State n r q → ℝ)
    (_hS : 0 < S (k := k) f)
    (Y : Configuration (n := n) (q := q) (k := k) (r := r) →
      SeatPair (k := k) (r := r) → ℝ) : ℝ :=
  mean (fun x : Configuration (n := n) (q := q) (k := k) (r := r) =>
    ∑ t : SeatPair (k := k) (r := r), gradient f t x ^ 2 * Y x t) / S (k := k) f

theorem L_by_destination (f : State n r q → ℝ) (x : SimpleArr n q k r) :
    L f x = ∑ y, (Fintype.card (ToSeat x y) : ℝ) * (f (family x.val x.property) - f y) := by
  have hc (y : State n r q) :
      (Fintype.card (ToSeat x y) : ℝ) * (f (family x.val x.property) - f y) =
      ∑ t : Sym2 (Seat k r), if Active t x ∧ dest x t = y then
        f (family x.val x.property) - f y else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [ToSeat,Fintype.card_subtype]
  simp_rw [hc]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases ht : Active t x
  · simp [gradient,grad,ht,dest]
  · simp [gradient,grad,ht]

theorem L_eq_laplacian (s : Parameters) (hA : 0 < s.A)
    (f : State s.n s.r s.d → ℝ) (x : SimpleArr s.n s.d k s.r) :
    L f x = laplacian s.A (paperKernel s) f (family x.val x.property) := by
  have row : ∀ z, ∑ y, paperKernel s z y = 1 := by
    intro z
    exact proposalKernel_row_sum acceptedMove (1 / (2 * s.A)) z
  rw [L_by_destination,laplacian_eq_sum_differences _ row,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : family x.val x.property = y
  · simp [h]
  unfold paperKernel switchKernel
  rw [proposalKernel_offdiag _ _ h,proposalCount_eq_twice]
  push_cast
  field_simp
  ring

theorem S_eq_two_inner_laplacian (s : Parameters) (hr : 0 < s.r)
    (hkr : k * s.r = s.n * s.d) (hA : 0 < s.A) (f : State s.n s.r s.d → ℝ) :
    S (k := k) f = 2 * inner f (laplacian s.A (paperKernel s) f) := by
  rw [S_eq_two_inner_L]
  congr 1
  unfold inner
  simp_rw [L_eq_laplacian s hA]
  exact mean_family hr hkr (fun y => f y * laplacian s.A (paperKernel s) f y)

end RHM.Seats
