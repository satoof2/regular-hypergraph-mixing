import RHM.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! RHM-16-1: product and square rules for a Laplacian written as a finite
sum over moves, with the convention `Δ f = old value − new value`.

For a state `x`, a finite set of moves `s x`, rates `w x t` and destinations
`dest x t`, set `moveLap f x = ∑ t ∈ s x, w x t * (f x − f (dest x t))`. Then
`moveLap (U V) = U · moveLap V + V · moveLap U − ∑ w ΔU ΔV`.
A rejected move (`dest x t = x`) contributes zero; an `Option`-valued move
`move x t` is covered by `dest x t := (move x t).getD x`. -/
namespace RHM.Parts.P16S1

open Finset

variable {Ω T : Type*}

/-- Old value minus new value of `f` along the move `t` from `x`. -/
def delta (dest : Ω → T → Ω) (f : Ω → ℝ) (x : Ω) (t : T) : ℝ :=
  f x - f (dest x t)

/-- Laplacian over a finite (state-dependent) set of weighted moves. -/
def moveLap (s : Ω → Finset T) (w : Ω → T → ℝ) (dest : Ω → T → Ω)
    (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ t ∈ s x, w x t * delta dest f x t

/-- Pointwise product rule for one move. -/
theorem delta_mul (dest : Ω → T → Ω) (U V : Ω → ℝ) (x : Ω) (t : T) :
    delta dest (fun y => U y * V y) x t =
      U x * delta dest V x t + V x * delta dest U x t -
        delta dest U x t * delta dest V x t := by
  unfold delta; ring

/-- Product rule: `L(UV) = U LV + V LU − ∑ w ΔU ΔV`. -/
theorem moveLap_mul (s : Ω → Finset T) (w : Ω → T → ℝ) (dest : Ω → T → Ω)
    (U V : Ω → ℝ) (x : Ω) :
    moveLap s w dest (fun y => U y * V y) x =
      U x * moveLap s w dest V x + V x * moveLap s w dest U x -
        ∑ t ∈ s x, w x t * (delta dest U x t * delta dest V x t) := by
  unfold moveLap
  simp_rw [delta_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Square rule: `L(U²) = 2U LU − ∑ w (ΔU)²`. -/
theorem moveLap_sq (s : Ω → Finset T) (w : Ω → T → ℝ) (dest : Ω → T → Ω)
    (U : Ω → ℝ) (x : Ω) :
    moveLap s w dest (fun y => U y ^ 2) x =
      2 * U x * moveLap s w dest U x -
        ∑ t ∈ s x, w x t * delta dest U x t ^ 2 := by
  have h := moveLap_mul s w dest U U x
  simp_rw [← sq] at h
  rw [h]; ring

/-- With nonnegative rates the square rule gives `L(U²) ≤ 2U LU`. -/
theorem moveLap_sq_le (s : Ω → Finset T) (w : Ω → T → ℝ) (dest : Ω → T → Ω)
    {x : Ω} (hw : ∀ t ∈ s x, 0 ≤ w x t) (U : Ω → ℝ) :
    moveLap s w dest (fun y => U y ^ 2) x ≤ 2 * U x * moveLap s w dest U x := by
  rw [moveLap_sq]
  have : 0 ≤ ∑ t ∈ s x, w x t * delta dest U x t ^ 2 :=
    Finset.sum_nonneg fun t ht => mul_nonneg (hw t ht) (sq_nonneg _)
  linarith

/-- Linearity in the observable (used when centering `U = C − p`). -/
theorem moveLap_sub_const (s : Ω → Finset T) (w : Ω → T → ℝ)
    (dest : Ω → T → Ω) (U : Ω → ℝ) (c : ℝ) (x : Ω) :
    moveLap s w dest (fun y => U y - c) x = moveLap s w dest U x := by
  unfold moveLap delta
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

section Kernel
variable [Fintype Ω]

/-- A row-stochastic kernel acts by differences (same statement as
`RHM.laplacian_eq_sum_differences` in `RHM.Chain`, reproved here so that this
module depends only on `RHM.Basic`). -/
theorem laplacian_eq_sum_diff (P : Kernel Ω) (hrow : ∀ x, ∑ y, P x y = 1)
    (A : ℝ) (f : Observable Ω) (x : Ω) :
    laplacian A P f x = A * ∑ y, P x y * (f x - f y) := by
  have hs : ∑ y, P x y * (f x - f y) = f x - ∑ y, P x y * f y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
  rw [hs]; rfl

/-- Product rule for the common `RHM.laplacian` of a row-stochastic kernel:
every state is a move, with rate `P x y`, multiplied by `A`. -/
theorem laplacian_mul (P : Kernel Ω) (hrow : ∀ x, ∑ y, P x y = 1) (A : ℝ)
    (U V : Observable Ω) (x : Ω) :
    laplacian A P (fun y => U y * V y) x =
      U x * laplacian A P V x + V x * laplacian A P U x -
        A * ∑ y, P x y * ((U x - U y) * (V x - V y)) := by
  rw [laplacian_eq_sum_diff P hrow, laplacian_eq_sum_diff P hrow,
    laplacian_eq_sum_diff P hrow]
  have h := moveLap_mul (fun _ => (Finset.univ : Finset Ω)) (fun x y => P x y)
    (fun _ y => y) U V x
  simp only [moveLap, delta] at h
  rw [h]; ring

/-- Square rule for the common `RHM.laplacian`. -/
theorem laplacian_sq (P : Kernel Ω) (hrow : ∀ x, ∑ y, P x y = 1) (A : ℝ)
    (U : Observable Ω) (x : Ω) :
    laplacian A P (fun y => U y ^ 2) x =
      2 * U x * laplacian A P U x - A * ∑ y, P x y * (U x - U y) ^ 2 := by
  have h := laplacian_mul P hrow A U U x
  simp_rw [← sq] at h
  rw [h]; ring

end Kernel

end RHM.Parts.P16S1
