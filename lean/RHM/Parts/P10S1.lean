import RHM.Basic
import Mathlib.Tactic.FieldSimp

/-!
# RHM-10-1: double counting of vertex degrees

`main.tex` L51: a state is a family of `m = nd/r` distinct `r`-subsets of `[n]` in
which each vertex occurs `d` times. Counting incidences `(v, e)` with `v ∈ e` by
vertices and by edges gives `r · |h| = n · d`.
-/
namespace RHM

/-- Incidence double count for any finite family of `r`-subsets of `Fin n`. -/
theorem sum_degree_eq_mul_card {n r : ℕ} (h : Finset (Edge n r)) :
    ∑ v : Fin n, (h.filter (fun e => v ∈ e.val)).card = r * h.card := by
  classical
  calc ∑ v : Fin n, (h.filter (fun e => v ∈ e.val)).card
      = ∑ v : Fin n, ∑ e ∈ h, if v ∈ e.val then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
    _ = ∑ e ∈ h, ∑ v : Fin n, if v ∈ e.val then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ h, r := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, e.property]
    _ = r * h.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every state satisfies `r · (number of edges) = n · d`. -/
theorem State.r_mul_card {n r d : ℕ} (h : State n r d) : r * h.val.card = n * d := by
  rw [← sum_degree_eq_mul_card h.val]
  simp [h.property]

/-- `r` divides `n · d` whenever a state exists. -/
theorem State.r_dvd {n r d : ℕ} (h : State n r d) : r ∣ n * d :=
  ⟨h.val.card, h.r_mul_card.symm⟩

/-- Natural-number form `|h| = n · d / r` (requires `r > 0`). -/
theorem State.card_eq_div {n r d : ℕ} (h : State n r d) (hr : 0 < r) :
    h.val.card = n * d / r := by
  rw [← h.r_mul_card, Nat.mul_div_cancel_left _ hr]

/-- Real form `|h| = n d / r` (requires `r ≠ 0`). -/
theorem State.card_eq_real {n r d : ℕ} (h : State n r d) (hr : r ≠ 0) :
    (h.val.card : ℝ) = (n : ℝ) * d / r := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have := congrArg (fun x : ℕ => (x : ℝ)) h.r_mul_card
  push_cast at this
  field_simp
  linarith

/-- The edge count of a state equals the manuscript's `m = nd/r` (`Parameters.m`). -/
theorem State.card_eq_m (s : Parameters) (h : State s.n s.r s.d) (hr : s.r ≠ 0) :
    (h.val.card : ℝ) = s.m := by
  rw [h.card_eq_real hr, Parameters.m]

/-- Same, under the feasibility hypothesis `2 ≤ r`. -/
theorem Feasible.card_eq_m {s : Parameters} (hs : Feasible s) (h : State s.n s.r s.d) :
    (h.val.card : ℝ) = s.m :=
  State.card_eq_m s h (by have := hs.uniformity; omega)

end RHM
