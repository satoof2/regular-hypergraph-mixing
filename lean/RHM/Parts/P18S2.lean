import RHM.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RHM-18-2: vertex Poincaré inequality by two-step comparison (finite core)

main.tex (7f61b43) L240-243, equation `poin`: `⟨u, K u⟩ ≥ c'_r Var u` in the uniform vertex
inner product, where `K u (i) = E_j w_ij (u_i - u_j)`. For pairs of large weight the paper
compares directly; for the other pairs it averages
`(u_i - u_j)² ≤ 2[(u_i - u_l)² + (u_l - u_j)²]` over a positive fraction of relay vertices `l`.

Here this is proved for an arbitrary finite vertex type `V` and an arbitrary nonnegative
weight `w`. The pair condition is an argument (`RelayCondition`): each pair `i ≠ j` has
`τ ≤ w i j`, or at least `α · |V|` relays `l` with `τ ≤ w i l` and `τ ≤ w l j`.
Deriving this condition from the pseudometric, the row lower bound and the interior
correction (18-1, report 05) is left to the instantiation.

Main declarations:
* `RelayCondition` : the pair condition above.
* `sum_sq_sub_le_of_relay` : `α τ Σ_{i,j} (u_i-u_j)² ≤ (α+4) Σ_{i,j} w_ij (u_i-u_j)²`
  (no symmetry of `w` needed).
* `vertexOp` : `K u (i) = (Σ_j w_ij (u_i - u_j)) / |V|`.
* `inner_vertexOp_eq` : for symmetric `w`, `⟨u, K u⟩ = (Σ_{i,j} w_ij (u_i-u_j)²) / (2|V|²)`.
* `sum_sq_sub_eq_variance` : `Σ_{i,j} (u_i-u_j)² = 2 |V|² Var u`.
* `variance_le_inner_vertexOp` : `α τ Var u ≤ (α+4) ⟨u, K u⟩`, i.e. `poin` with
  `c' = α τ / (α + 4)`.
* `poincare_of_relay` : the same written as `c' * Var u ≤ ⟨u, K u⟩`.
-/

namespace RHM.Parts.P18S2

open Finset

noncomputable section

variable {V : Type*} [Fintype V]

/-- Pair condition: direct weight at least `τ`, or at least `α |V|` relays with both
weights at least `τ`. Only pairs `i ≠ j` are constrained. -/
def RelayCondition (w : V → V → ℝ) (τ α : ℝ) : Prop :=
  ∀ i j, i ≠ j → τ ≤ w i j ∨
    α * (Fintype.card V : ℝ) ≤
      ((univ.filter (fun l => τ ≤ w i l ∧ τ ≤ w l j)).card : ℝ)

/-- The vertex operator `K u (i) = E_j w_ij (u_i - u_j)` (uniform average over `j`). -/
def vertexOp (w : V → V → ℝ) (u : V → ℝ) : V → ℝ :=
  fun i => (∑ j, w i j * (u i - u j)) / (Fintype.card V : ℝ)

/-- Per-pair bound: `α τ |V| (u_i-u_j)²` is at most `α |V|` times the direct term plus twice
the sum of both path terms over all `l`. -/
theorem pair_bound (w : V → V → ℝ) (u : V → ℝ) {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hw : ∀ i j, 0 ≤ w i j) (hR : RelayCondition w τ α) (i j : V) :
    α * τ * (Fintype.card V : ℝ) * (u i - u j) ^ 2 ≤
      α * (Fintype.card V : ℝ) * (w i j * (u i - u j) ^ 2) +
        2 * ∑ l, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) := by
  have hT : 0 ≤ ∑ l, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) :=
    sum_nonneg fun l _ => add_nonneg (mul_nonneg (hw i l) (sq_nonneg _))
      (mul_nonneg (hw l j) (sq_nonneg _))
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    positivity
  rcases hR i j hij with hd | hG
  · -- direct comparison
    have h1 : τ * (u i - u j) ^ 2 ≤ w i j * (u i - u j) ^ 2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    have h2 : α * (Fintype.card V : ℝ) * (τ * (u i - u j) ^ 2) ≤
        α * (Fintype.card V : ℝ) * (w i j * (u i - u j) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  · -- average over the relays
    set G := univ.filter (fun l => τ ≤ w i l ∧ τ ≤ w l j) with hGdef
    have hloc : ∀ l ∈ G, τ * (u i - u j) ^ 2 ≤
        2 * (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) := by
      intro l hl
      obtain ⟨h1, h2⟩ := (mem_filter.mp hl).2
      have hsq : (u i - u j) ^ 2 ≤ 2 * ((u i - u l) ^ 2 + (u l - u j) ^ 2) := by
        nlinarith [sq_nonneg (u i - 2 * u l + u j)]
      have a1 : τ * (u i - u l) ^ 2 ≤ w i l * (u i - u l) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have a2 : τ * (u l - u j) ^ 2 ≤ w l j * (u l - u j) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have a3 : τ * (u i - u j) ^ 2 ≤ τ * (2 * ((u i - u l) ^ 2 + (u l - u j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq hτ.le
      nlinarith
    have hsumG : (G.card : ℝ) * (τ * (u i - u j) ^ 2) ≤
        2 * ∑ l ∈ G, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hloc
    have hsub : ∑ l ∈ G, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) ≤
        ∑ l, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ =>
        add_nonneg (mul_nonneg (hw i l) (sq_nonneg _)) (mul_nonneg (hw l j) (sq_nonneg _))
    have hcard : α * (Fintype.card V : ℝ) * (τ * (u i - u j) ^ 2) ≤
        (G.card : ℝ) * (τ * (u i - u j) ^ 2) :=
      mul_le_mul_of_nonneg_right hG (by positivity)
    have hE : 0 ≤ α * (Fintype.card V : ℝ) * (w i j * (u i - u j) ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (hw i j) (sq_nonneg _))
    nlinarith

/-- Two-step comparison in sum form. Symmetry of `w` is not used. -/
theorem sum_sq_sub_le_of_relay [Nonempty V] (w : V → V → ℝ) (u : V → ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hw : ∀ i j, 0 ≤ w i j) (hR : RelayCondition w τ α) :
    α * τ * ∑ i, ∑ j, (u i - u j) ^ 2 ≤
      (α + 4) * ∑ i, ∑ j, w i j * (u i - u j) ^ 2 := by
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum := sum_le_sum fun i (_ : i ∈ univ) =>
    sum_le_sum fun j (_ : j ∈ univ) => pair_bound w u hτ hα hw hR i j
  -- the two path terms each sum to `|V| * S`
  have hA : ∑ i : V, ∑ _j : V, ∑ l, w i l * (u i - u l) ^ 2 =
      (Fintype.card V : ℝ) * ∑ i, ∑ j, w i j * (u i - u j) ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have hB : ∑ _i : V, ∑ j : V, ∑ l, w l j * (u l - u j) ^ 2 =
      (Fintype.card V : ℝ) * ∑ i, ∑ j, w i j * (u i - u j) ^ 2 := by
    rw [sum_const, card_univ, nsmul_eq_mul, sum_comm]
  have hrhs : ∑ i : V, ∑ j : V, (α * (Fintype.card V : ℝ) * (w i j * (u i - u j) ^ 2) +
        2 * ∑ l, (w i l * (u i - u l) ^ 2 + w l j * (u l - u j) ^ 2)) =
      (Fintype.card V : ℝ) * ((α + 4) * ∑ i, ∑ j, w i j * (u i - u j) ^ 2) := by
    simp only [sum_add_distrib, ← mul_sum]
    rw [hA, hB]; ring
  have hlhs : ∑ i : V, ∑ j : V, α * τ * (Fintype.card V : ℝ) * (u i - u j) ^ 2 =
      (Fintype.card V : ℝ) * (α * τ * ∑ i, ∑ j, (u i - u j) ^ 2) := by
    simp only [← mul_sum]; ring
  rw [hrhs, hlhs] at hsum
  exact le_of_mul_le_mul_left hsum hnpos

/-- For symmetric `w`: `Σ_i u_i Σ_j w_ij (u_i-u_j) = (1/2) Σ_{i,j} w_ij (u_i-u_j)²`. -/
theorem sum_mul_sum_eq_half (w : V → V → ℝ) (u : V → ℝ) (hsym : ∀ i j, w i j = w j i) :
    ∑ i, u i * ∑ j, w i j * (u i - u j) =
      (∑ i, ∑ j, w i j * (u i - u j) ^ 2) / 2 := by
  have hswap : ∑ i, ∑ j, w i j * (u j * (u j - u i)) =
      ∑ i, ∑ j, w i j * (u i * (u i - u j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym]
  have hexp : ∑ i, ∑ j, w i j * (u i - u j) ^ 2 =
      ∑ i, ∑ j, w i j * (u i * (u i - u j)) + ∑ i, ∑ j, w i j * (u j * (u j - u i)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hlhs : ∑ i, u i * ∑ j, w i j * (u i - u j) =
      ∑ i, ∑ j, w i j * (u i * (u i - u j)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [hlhs, hexp, hswap]; ring

/-- `⟨u, K u⟩ = (Σ_{i,j} w_ij (u_i-u_j)²) / (2 |V|²)` for symmetric `w`. -/
theorem inner_vertexOp_eq (w : V → V → ℝ) (u : V → ℝ) (hsym : ∀ i j, w i j = w j i) :
    RHM.inner u (vertexOp w u) =
      (∑ i, ∑ j, w i j * (u i - u j) ^ 2) / (2 * (Fintype.card V : ℝ) ^ 2) := by
  have h := sum_mul_sum_eq_half w u hsym
  simp only [RHM.inner, RHM.mean, vertexOp]
  have : ∑ x, u x * ((∑ j, w x j * (u x - u j)) / (Fintype.card V : ℝ)) =
      (∑ i, u i * ∑ j, w i j * (u i - u j)) / (Fintype.card V : ℝ) := by
    rw [Finset.sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [this, h]
  rw [div_div, div_div]; ring

/-- `Σ_{i,j} (u_i-u_j)² = 2 |V|² Var u`. -/
theorem sum_sq_sub_eq_variance [Nonempty V] (u : V → ℝ) :
    ∑ i, ∑ j, (u i - u j) ^ 2 = 2 * (Fintype.card V : ℝ) ^ 2 * RHM.variance u := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  have hv0 : ∑ x, (u x - RHM.mean u) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, RHM.mean, mul_div_cancel₀ _ hn0,
      sub_self]
  have hvar : RHM.variance u = (∑ x, (u x - RHM.mean u) ^ 2) / (Fintype.card V : ℝ) := by
    simp only [RHM.variance, RHM.inner, RHM.mean, sq]
  have hdiff : ∀ i j, (u i - u j) ^ 2 = (u i - RHM.mean u) ^ 2 + (u j - RHM.mean u) ^ 2 -
      2 * ((u i - RHM.mean u) * (u j - RHM.mean u)) := fun i j => by ring
  simp only [hdiff, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, hv0, mul_zero, zero_mul, sub_zero]
  rw [hvar]
  field_simp; ring

/-- Vertex Poincaré inequality `poin` in the form `α τ Var u ≤ (α+4) ⟨u, K u⟩`. -/
theorem variance_le_inner_vertexOp [Nonempty V] (w : V → V → ℝ) (u : V → ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hR : RelayCondition w τ α) :
    α * τ * RHM.variance u ≤ (α + 4) * RHM.inner u (vertexOp w u) := by
  have h := sum_sq_sub_le_of_relay w u hτ hα hw hR
  rw [sum_sq_sub_eq_variance u] at h
  rw [inner_vertexOp_eq w u hsym]
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < 2 * (Fintype.card V : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hc]
  nlinarith

/-- `poin` with the explicit constant `c' = α τ / (α + 4)`. -/
theorem poincare_of_relay [Nonempty V] (w : V → V → ℝ) (u : V → ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hR : RelayCondition w τ α) :
    α * τ / (α + 4) * RHM.variance u ≤ RHM.inner u (vertexOp w u) := by
  have h := variance_le_inner_vertexOp w u hτ hα hw hsym hR
  have h4 : 0 < α + 4 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h4]
  linarith

end

end RHM.Parts.P18S2
