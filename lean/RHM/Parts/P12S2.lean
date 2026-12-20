import RHM.Basic
import RHM.Parts.P12S1
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# RHM-12-2: the energy identity `S = 2⟨f, Lf⟩` for involutive moves

`main.tex` L135 (7f61b43): a transposition `t` of seats is active if it preserves
simplicity and changes the family; `g_t(x) = f(x) - f(xt)` for active moves and zero
otherwise; then `Lf = ∑_t g_t = A(I-P)f` and `S = μ ∑_t g_t² = 2⟨f, Lf⟩`.

This module proves the second equality without the kernel of RHM-10.

* `Involutive`: the abstract finite setting. Moves `t : T` act on a finite type `Ω`;
  on the active set of `t`, the action of `t` is an involution preserving that set.
  `inner_moveLap` gives the polarized identity `⟨h, Lf⟩ = ½ mean ∑_t g_t(h) g_t(f)`,
  and `energy_eq_two_inner` gives `S = 2⟨f, Lf⟩` with the uniform mean of `RHM.Basic`.
* `Seats`: the instance on simple arrangements of `RHM.P12S1`. A move is an unordered
  seat pair `t : Sym2 (Seat k r)`; it acts by the transposition when the result is
  simple and is the identity otherwise. Active means: the result is simple and the
  family changes. `seat_energy_eq_two_inner` is `S = 2⟨f, Lf⟩` on arrangements, with
  `f` pulled back along `family`.

The identity `Lf = A(I-P)f` (matching active seat pairs with legal proposals, with
multiplicities) is the part of RHM-12 that waits for RHM-10. `energy_eq_two_inner_laplacian`
takes it as a hypothesis.
-/
namespace RHM
namespace P12S2

open Finset Function

/-! ## The abstract identity -/

section Involutive

variable {Ω T : Type*} [Fintype Ω] [Fintype T]
variable (act : T → Ω → Ω) (active : T → Ω → Prop) [∀ t x, Decidable (active t x)]

/-- The gradient of `f` along move `t`: `f x - f (x t)` when `t` is active at `x`, else `0`. -/
def grad (f : Ω → ℝ) (t : T) (x : Ω) : ℝ :=
  if active t x then f x - f (act t x) else 0

/-- `Lf = ∑_t g_t`. -/
def moveLap (f : Ω → ℝ) : Ω → ℝ := fun x => ∑ t, grad act active f t x

/-- `S = mean ∑_t g_t²` (uniform mean). -/
noncomputable def energy (f : Ω → ℝ) : ℝ := mean (fun x => ∑ t, grad act active f t x ^ 2)

/-- Each move is an involution of its active set. -/
def IsInvolutiveOnActive : Prop :=
  ∀ t x, active t x → active t (act t x) ∧ act t (act t x) = x

variable {act active}

/-- The total involution: `x ↦ x t` on the active set, identity elsewhere. -/
def tau (t : T) (x : Ω) : Ω := if active t x then act t x else x

omit [Fintype Ω] [Fintype T] in
theorem tau_involutive (h : IsInvolutiveOnActive act active) (t : T) :
    Involutive (tau (act := act) (active := active) t) := by
  intro x
  by_cases hx : active t x
  · simp [tau, hx, (h t x hx).1, (h t x hx).2]
  · simp [tau, hx]

omit [Fintype Ω] [Fintype T] in
theorem grad_tau (h : IsInvolutiveOnActive act active) (f : Ω → ℝ) (t : T) (x : Ω) :
    grad act active f t (tau (act := act) (active := active) t x) =
      -grad act active f t x := by
  by_cases hx : active t x
  · simp [grad, tau, hx, (h t x hx).1, (h t x hx).2]
  · simp [grad, tau, hx]

omit [Fintype T] in
/-- The key reindexing: `∑_x F(x t) g_t(x) = -∑_x F(x) g_t(x)`. -/
theorem sum_comp_tau_mul_grad (h : IsInvolutiveOnActive act active) (F f : Ω → ℝ) (t : T) :
    ∑ x, F (tau (act := act) (active := active) t x) * grad act active f t x =
      -∑ x, F x * grad act active f t x := by
  let e := (tau_involutive h t).toPerm
  rw [← Equiv.sum_comp e, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  show F (tau t (tau t x)) * grad act active f t (tau t x) = _
  rw [tau_involutive h t x, grad_tau h]
  ring

omit [Fintype T] in
/-- For one move: `∑_x g_t(h) g_t(f) = 2 ∑_x h g_t(f)`. -/
theorem sum_grad_mul_grad (h : IsInvolutiveOnActive act active) (u f : Ω → ℝ) (t : T) :
    ∑ x, grad act active u t x * grad act active f t x =
      2 * ∑ x, u x * grad act active f t x := by
  have hsplit : ∀ x, grad act active u t x * grad act active f t x =
      u x * grad act active f t x -
        u (tau (act := act) (active := active) t x) * grad act active f t x := by
    intro x
    by_cases hx : active t x
    · simp [grad, tau, hx]; ring
    · simp [grad, tau, hx]
  simp_rw [hsplit, sum_sub_distrib, sum_comp_tau_mul_grad h]
  ring

/-- **Polarized identity.** `⟨u, Lf⟩ = ½ mean ∑_t g_t(u) g_t(f)`. -/
theorem inner_moveLap (h : IsInvolutiveOnActive act active) (u f : Ω → ℝ) :
    2 * inner u (moveLap act active f) =
      mean (fun x => ∑ t, grad act active u t x * grad act active f t x) := by
  unfold inner mean moveLap
  rw [mul_div_assoc']
  congr 1
  have h1 : ∑ x, u x * ∑ t, grad act active f t x = ∑ t, ∑ x, u x * grad act active f t x := by
    simp_rw [mul_sum]; exact sum_comm
  have h2 : ∑ x, ∑ t, grad act active u t x * grad act active f t x =
      ∑ t, ∑ x, grad act active u t x * grad act active f t x := sum_comm
  rw [h1, h2, mul_sum]
  exact sum_congr rfl fun t _ => (sum_grad_mul_grad h u f t).symm

/-- **Energy identity.** `S = mean ∑_t g_t² = 2⟨f, Lf⟩`. -/
theorem energy_eq_two_inner (h : IsInvolutiveOnActive act active) (f : Ω → ℝ) :
    energy act active f = 2 * inner f (moveLap act active f) := by
  rw [inner_moveLap h, energy]
  simp_rw [sq]

theorem energy_nonneg (f : Ω → ℝ) : 0 ≤ energy act active f := by
  unfold energy mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun t _ => sq_nonneg _)
    (Nat.cast_nonneg _)

/-- With `Lf = A(I-P)f` supplied as a hypothesis (the RHM-10 part of RHM-12),
`S = 2⟨f, A(I-P)f⟩`. -/
theorem energy_eq_two_inner_laplacian (h : IsInvolutiveOnActive act active)
    (A : ℝ) (P : Kernel Ω) (f : Ω → ℝ)
    (hL : moveLap act active f = laplacian A P f) :
    energy act active f = 2 * inner f (laplacian A P f) := by
  rw [energy_eq_two_inner h, hL]

end Involutive

/-! ## Seat transpositions on simple arrangements -/

section Seats

open P12S1

variable {n q k r : ℕ}

/-- The transposition of an unordered seat pair (the identity on the diagonal). -/
def seatSwap (t : Sym2 (Seat k r)) : Equiv.Perm (Seat k r) :=
  Sym2.lift ⟨fun s s' => Equiv.swap s s', fun s s' => Equiv.swap_comm s s'⟩ t

theorem seatSwap_mk (s s' : Seat k r) : seatSwap s(s, s') = Equiv.swap s s' := rfl

theorem seatSwap_involutive (t : Sym2 (Seat k r)) (y : Seat k r) :
    seatSwap t (seatSwap t y) = y := by
  induction t using Sym2.ind with
  | h s s' => simp [seatSwap_mk]

/-- The arrangement `x t`: the token in seat `s` moves to seat `s'` and back. -/
def swapArr (t : Sym2 (Seat k r)) (x : Arr n q k r) : Arr n q k r := x.trans (seatSwap t)

theorem swapArr_swapArr (t : Sym2 (Seat k r)) (x : Arr n q k r) :
    swapArr t (swapArr t x) = x := by
  exact Equiv.ext fun a => by simp only [swapArr, Equiv.trans_apply, seatSwap_involutive]

open Classical in
/-- The action on simple arrangements: `x t` if it is simple, else `x`. -/
noncomputable def act (t : Sym2 (Seat k r)) (x : SimpleArr n q k r) : SimpleArr n q k r :=
  if h : IsSimple (swapArr t x.1) then ⟨swapArr t x.1, h⟩ else x

/-- Active: `x t` is simple and has a different family. -/
def Active (t : Sym2 (Seat k r)) (x : SimpleArr n q k r) : Prop :=
  ∃ h : IsSimple (swapArr t x.1), family _ h ≠ family x.1 x.2

theorem act_of_simple {t : Sym2 (Seat k r)} {x : SimpleArr n q k r}
    (h : IsSimple (swapArr t x.1)) : act t x = ⟨swapArr t x.1, h⟩ := by
  simp [act, h]

theorem active_iff (t : Sym2 (Seat k r)) (x : SimpleArr n q k r) :
    Active t x ↔ IsSimple (swapArr t x.1) ∧
      family (act t x).1 (act t x).2 ≠ family x.1 x.2 := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    have := act_of_simple (x := x) h
    rw [this]; exact hne
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    rw [act_of_simple h] at hne; exact hne

theorem isInvolutiveOnActive :
    IsInvolutiveOnActive (act (n := n) (q := q) (k := k) (r := r)) Active := by
  intro t x ⟨h, hne⟩
  have hx1 : act t x = ⟨swapArr t x.1, h⟩ := act_of_simple h
  have hback : IsSimple (swapArr t (act t x).1) := by
    rw [hx1]; simpa [swapArr_swapArr] using x.2
  have hx2 : act t (act t x) = x := by
    rw [act_of_simple hback]
    apply Subtype.ext
    show swapArr t (act t x).1 = x.1
    rw [hx1]; exact swapArr_swapArr t x.1
  refine ⟨⟨hback, ?_⟩, hx2⟩
  have e : (⟨swapArr t (act t x).1, hback⟩ : SimpleArr n q k r) = x := by
    rw [← act_of_simple hback]; exact hx2
  intro heq
  apply hne
  have e1 : family (swapArr t (act t x).1) hback = family x.1 x.2 := by
    have := congrArg (fun y : SimpleArr n q k r => family y.1 y.2) e
    simpa using this
  have e2 : family (act t x).1 (act t x).2 = family (swapArr t x.1) h := by
    rw [hx1]
  rw [← e2, ← heq, e1]

open Classical in
/-- **Energy identity on arrangements** (main.tex L135, second display):
for `f` on states pulled back along `family`, `S = μ ∑_t g_t² = 2⟨f, Lf⟩_μ`,
where `t` runs over unordered seat pairs and `μ` is uniform on simple arrangements. -/
theorem seat_energy_eq_two_inner (f : State n r q → ℝ) :
    energy (act (n := n) (q := q) (k := k) (r := r)) Active
        (fun x => f (family x.1 x.2)) =
      2 * inner (fun x : SimpleArr n q k r => f (family x.1 x.2))
        (moveLap act Active (fun x => f (family x.1 x.2))) :=
  energy_eq_two_inner isInvolutiveOnActive _

open Classical in
/-- The same with an arbitrary function on arrangements. -/
theorem seat_energy_eq_two_inner' (F : SimpleArr n q k r → ℝ) :
    energy (act (n := n) (q := q) (k := k) (r := r)) Active F =
      2 * inner F (moveLap act Active F) :=
  energy_eq_two_inner isInvolutiveOnActive F

end Seats

end P12S2
end RHM
