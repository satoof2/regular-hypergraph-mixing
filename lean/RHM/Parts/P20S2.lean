import RHM.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# RHM-20-2: positive semidefiniteness and the global second moment (finite core)

main.tex (7f61b43) L293-301, subsection "Correlations of links":
`B_ij = E_a Z_{i a} Z_{j a}`, `H_ij = ⟨Z_i, (Σ_b K_b) Z_j⟩_a`; "Both `B, H` are positive
semidefinite, hence `E_ij B_ij H_ij ≥ 0`. For `V = E_ij B_ij²`, `poin` on rows and columns
gives `ℒ V ≥ 4 c'_r V - O_r(R_{r-1} + 1/n)`". Report 06, proofs 1 and 4 (global square mean).

Everything here is a finite statement over arbitrary finite types. The drift formula of `ℒ V`
(product rule, off-diagonal drift of `B`, diagonal cost), the Poincaré inequality for the
vertex operator and the nonnegativity of the free-coordinate operator are arguments.
No concentration from ticket 19 is used: `R` enters only as a number.

Main declarations:
* `gram Z i j = E_a Z i a * Z j a` (the matrix `B`), `opGram Z A i j = ⟨Z i, A (Z j)⟩` (`H`).
* `quadForm_gram_nonneg`, `quadForm_opGram_nonneg` : both are positive semidefinite.
* `sum_gram_mul_nonneg` : `Σ_ij B_ij M_ij ≥ 0` for every `M` with nonnegative quadratic form.
* `mean_gram_mul_opGram_nonneg` : `E_ij B_ij H_ij ≥ 0` (paper's normalisation).
* `trace_mul_nonneg_of_posSemidef` : Mathlib form, `0 ≤ tr (M H)` for real PSD `M, H`.
* `cross_term_lower` : `2 c (V - E_i m_i²) ≤ E_ij B_ij ((KB)_ij + (BK)_ij)` from `poin`.
* `sqMean_drift_lower`, `sqMean_drift_lower_of_rowMean_le` : the `ℒ V` lower bound.
* `abs_rowMean_gram_le` : `|m_i| ≤ R + |bad| / |α|` (absolute row mean of `B`).
* `sqMean_gram_drift_lower` : everything combined for `B = gram Z`, `H = opGram Z A`.
-/

namespace RHM.Parts.P20S2

open Finset

noncomputable section

/-! ### Uniform means -/

section Mean

variable {Ω : Type*} [Fintype Ω]

theorem mean_add (f g : Ω → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Ω → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean, sum_sub_distrib, sub_div]

theorem mean_const_mul (c : ℝ) (f : Ω → ℝ) : mean (fun x => c * f x) = c * mean f := by
  simp [mean, ← mul_sum, mul_div_assoc]

theorem mean_const [Nonempty Ω] (c : ℝ) : mean (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [mean, hc]

theorem mean_le_mean {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem abs_mean_le (f : Ω → ℝ) : |mean f| ≤ mean (fun x => |f x|) := by
  unfold mean
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_comm {β : Type*} [Fintype β] (F : Ω → β → ℝ) :
    mean (fun x => mean (fun y => F x y)) = mean (fun y => mean (fun x => F x y)) := by
  simp only [mean, ← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm]

theorem mean_mean_eq (F : Ω → Ω → ℝ) :
    mean (fun x => mean (fun y => F x y)) =
      (∑ x, ∑ y, F x y) / ((Fintype.card Ω : ℝ) * Fintype.card Ω) := by
  simp only [mean, ← sum_div, div_div]

theorem mean_indicator (s : Finset Ω) [DecidablePred (· ∈ s)] :
    mean (fun x => if x ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) / Fintype.card Ω := by
  simp only [mean, sum_boole]
  congr 3
  ext x; simp

/-- `Var f = E f² - (E f)²` for the uniform mean (`RHM.variance`). -/
theorem variance_eq [Nonempty Ω] (f : Ω → ℝ) :
    variance f = mean (fun x => f x ^ 2) - mean f ^ 2 := by
  unfold variance inner
  set μ := mean f
  have h : (fun x => (f x - μ) * (f x - μ)) = fun x => f x ^ 2 + ((-2 * μ) * f x + μ ^ 2) := by
    funext x; ring
  rw [h, mean_add, mean_add, mean_const_mul, mean_const]
  ring

end Mean

/-! ### The matrices `B` and `H` and positive semidefiniteness -/

section Gram

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- `B_ij = E_a Z_{i a} Z_{j a}` (uniform mean over the free coordinates `a`). -/
def gram (Z : ι → α → ℝ) : ι → ι → ℝ := fun i j => mean (fun a => Z i a * Z j a)

/-- `H_ij = ⟨Z_i, A Z_j⟩_a` for an operator `A` on functions of the free coordinates. -/
def opGram (Z : ι → α → ℝ) (A : (α → ℝ) →ₗ[ℝ] (α → ℝ)) : ι → ι → ℝ :=
  fun i j => inner (Z i) (A (Z j))

/-- Quadratic form `Σ_ij v_i M_ij v_j` (unnormalised). -/
def quadForm (M : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * M i j * v j

omit [Fintype ι] in
theorem gram_symm (Z : ι → α → ℝ) (i j : ι) : gram Z i j = gram Z j i := by
  simp only [gram, mul_comm]

/-- `Σ_ij B_ij M_ij = E_a Σ_ij Z_{ia} M_ij Z_{ja}`. -/
theorem sum_gram_mul (Z : ι → α → ℝ) (M : ι → ι → ℝ) :
    ∑ i, ∑ j, gram Z i j * M i j = mean (fun a => quadForm M (fun i => Z i a)) := by
  simp only [gram, quadForm, mean, sum_div, sum_mul]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- **Trace of a product with a Gram matrix.** If `M` has nonnegative quadratic form
(no symmetry needed), then `Σ_ij B_ij M_ij ≥ 0`. -/
theorem sum_gram_mul_nonneg (Z : ι → α → ℝ) {M : ι → ι → ℝ}
    (hM : ∀ v, 0 ≤ quadForm M v) : 0 ≤ ∑ i, ∑ j, gram Z i j * M i j := by
  rw [sum_gram_mul]
  exact div_nonneg (sum_nonneg fun a _ => hM _) (Nat.cast_nonneg _)

/-- `B` is positive semidefinite: `Σ_ij v_i B_ij v_j = E_a (Σ_i v_i Z_{ia})²`. -/
theorem quadForm_gram (Z : ι → α → ℝ) (v : ι → ℝ) :
    quadForm (gram Z) v = mean (fun a => (∑ i, v i * Z i a) ^ 2) := by
  have h : quadForm (gram Z) v = ∑ i, ∑ j, gram Z i j * (v i * v j) := by
    unfold quadForm
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, sum_gram_mul]
  congr 1; funext a
  simp only [quadForm, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quadForm_gram_nonneg (Z : ι → α → ℝ) (v : ι → ℝ) : 0 ≤ quadForm (gram Z) v := by
  rw [quadForm_gram]
  exact div_nonneg (sum_nonneg fun a _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- `Σ_ij v_i H_ij v_j = ⟨Σ_i v_i Z_i, A (Σ_i v_i Z_i)⟩`. -/
theorem quadForm_opGram (Z : ι → α → ℝ) (A : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (v : ι → ℝ) :
    quadForm (opGram Z A) v = inner (∑ i, v i • Z i) (A (∑ i, v i • Z i)) := by
  simp only [quadForm, opGram, inner, mean, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, sum_div]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- `H` is positive semidefinite when `A` is a nonnegative operator. -/
theorem quadForm_opGram_nonneg (Z : ι → α → ℝ) {A : (α → ℝ) →ₗ[ℝ] (α → ℝ)}
    (hA : ∀ f, 0 ≤ inner f (A f)) (v : ι → ℝ) : 0 ≤ quadForm (opGram Z A) v := by
  rw [quadForm_opGram]; exact hA _

/-- **`E_ij B_ij H_ij ≥ 0`** in the paper's normalisation. Only nonnegativity of `A`
is used; neither `B` nor `H` is required to have nonnegative entries. -/
theorem mean_gram_mul_opGram_nonneg (Z : ι → α → ℝ) {A : (α → ℝ) →ₗ[ℝ] (α → ℝ)}
    (hA : ∀ f, 0 ≤ inner f (A f)) :
    0 ≤ mean (fun i => mean (fun j => gram Z i j * opGram Z A i j)) := by
  rw [mean_mean_eq]
  exact div_nonneg (sum_gram_mul_nonneg Z (quadForm_opGram_nonneg Z hA)) (by positivity)

/-- Mathlib form: for real positive semidefinite matrices, `0 ≤ tr (M H)`. -/
theorem trace_mul_nonneg_of_posSemidef {M H : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hH : H.PosSemidef) : 0 ≤ (M * H).trace := by
  classical
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.1 hM
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hP := hH.mul_mul_conjTranspose_same C
  unfold Matrix.trace
  refine sum_nonneg fun a _ => ?_
  have h := hP.2 (Pi.single a 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

end Gram

/-! ### The global second moment `V` -/

section Drift

variable {ι : Type*} [Fintype ι]

/-- Signed row mean `m_i = E_j B_ij`. -/
def rowMean (B : ι → ι → ℝ) (i : ι) : ℝ := mean (B i)

/-- `V = E_ij B_ij²`. -/
def sqMean (B : ι → ι → ℝ) : ℝ := mean (fun i => mean (fun j => B i j ^ 2))

/-- `(KB)_ij`: the vertex operator acting on the column `B_{·j}`, evaluated at `i`. -/
def leftAct (K : (ι → ℝ) → (ι → ℝ)) (B : ι → ι → ℝ) (i j : ι) : ℝ := K (fun l => B l j) i

/-- `(BK)_ij`: the vertex operator acting on the row `B_{i·}`, evaluated at `j`. -/
def rightAct (K : (ι → ℝ) → (ι → ℝ)) (B : ι → ι → ℝ) (i j : ι) : ℝ := K (B i) j

/-- The paper's `poin`: `c Var u ≤ ⟨u, K u⟩` in the uniform vertex inner product. -/
def Poincare (K : (ι → ℝ) → (ι → ℝ)) (c : ℝ) : Prop := ∀ u, c * variance u ≤ inner u (K u)

variable [Nonempty ι]

theorem mean_variance_rows (B : ι → ι → ℝ) :
    mean (fun i => variance (B i)) = sqMean B - mean (fun i => rowMean B i ^ 2) := by
  simp only [variance_eq, sqMean, rowMean]
  exact mean_sub _ _

theorem right_term_lower {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hK : Poincare K c)
    (B : ι → ι → ℝ) :
    c * (sqMean B - mean (fun i => rowMean B i ^ 2)) ≤
      mean (fun i => mean (fun j => B i j * rightAct K B i j)) := by
  rw [← mean_variance_rows, ← mean_const_mul]
  exact mean_le_mean fun i => hK (B i)

theorem left_term_lower {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hK : Poincare K c)
    {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) :
    c * (sqMean B - mean (fun i => rowMean B i ^ 2)) ≤
      mean (fun i => mean (fun j => B i j * leftAct K B i j)) := by
  have hcol : ∀ j, (fun l => B l j) = B j := fun j => funext fun l => hB l j
  rw [mean_comm, ← mean_variance_rows, ← mean_const_mul]
  refine mean_le_mean fun j => ?_
  have h := hK (B j)
  simp only [leftAct, hcol]
  calc c * variance (B j) ≤ inner (B j) (K (B j)) := h
    _ = mean (fun i => B i j * K (B j) i) := by
      unfold inner; congr 1; funext i; rw [hB i j]

/-- **Rows and columns.** For symmetric `B`, `poin` on every row and every column gives
`2 c (V - E_i m_i²) ≤ E_ij B_ij ((KB)_ij + (BK)_ij)`. -/
theorem cross_term_lower {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hK : Poincare K c)
    {B : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i) :
    2 * c * (sqMean B - mean (fun i => rowMean B i ^ 2)) ≤
      mean (fun i => mean (fun j => B i j * (leftAct K B i j + rightAct K B i j))) := by
  have h : (fun i => mean (fun j => B i j * (leftAct K B i j + rightAct K B i j))) =
      fun i => mean (fun j => B i j * leftAct K B i j) +
        mean (fun j => B i j * rightAct K B i j) := by
    funext i; rw [← mean_add]; congr 1; funext j; ring
  rw [h, mean_add]
  linarith [left_term_lower hK hB, right_term_lower hK B]

/-- **Lower bound for `ℒ V`.** Suppose the drift of `V` (a number `D`) satisfies
`2 E_ij B_ij (KB+BK)_ij + 4 E_ij B_ij H_ij - ε ≤ D` (product rule, off-diagonal drift and
diagonal cost; the error `ε` is an argument), `E_ij B_ij H_ij ≥ 0` and `poin` holds. Then
`4 c (V - E_i m_i²) - ε ≤ D`. -/
theorem sqMean_drift_lower {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hK : Poincare K c)
    {B H : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (hBH : 0 ≤ mean (fun i => mean (fun j => B i j * H i j))) {D ε : ℝ}
    (hD : 2 * mean (fun i => mean (fun j => B i j * (leftAct K B i j + rightAct K B i j))) +
        4 * mean (fun i => mean (fun j => B i j * H i j)) - ε ≤ D) :
    4 * c * (sqMean B - mean (fun i => rowMean B i ^ 2)) - ε ≤ D := by
  linarith [cross_term_lower hK hB]

/-- With `|m_i| ≤ M` and `c ≥ 0`: `4 c V - 4 c M² - ε ≤ D`. -/
theorem sqMean_drift_lower_of_rowMean_le {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (hK : Poincare K c) {B H : ι → ι → ℝ} (hB : ∀ i j, B i j = B j i)
    (hBH : 0 ≤ mean (fun i => mean (fun j => B i j * H i j))) {M : ℝ}
    (hm : ∀ i, |rowMean B i| ≤ M) {D ε : ℝ}
    (hD : 2 * mean (fun i => mean (fun j => B i j * (leftAct K B i j + rightAct K B i j))) +
        4 * mean (fun i => mean (fun j => B i j * H i j)) - ε ≤ D) :
    4 * c * sqMean B - 4 * c * M ^ 2 - ε ≤ D := by
  have h1 := sqMean_drift_lower hK hB hBH hD
  have h2 : mean (fun i => rowMean B i ^ 2) ≤ M ^ 2 := by
    calc mean (fun i => rowMean B i ^ 2) ≤ mean (fun _ : ι => M ^ 2) :=
          mean_le_mean fun i => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
      _ = M ^ 2 := mean_const _
  nlinarith

end Drift

/-! ### Absolute row means of `B = gram Z` -/

section RowMean

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- `m_i = E_a Z_{ia} (E_j Z_{ja})`. -/
theorem rowMean_gram (Z : ι → α → ℝ) (i : ι) :
    rowMean (gram Z) i = mean (fun a => Z i a * mean (fun j => Z j a)) := by
  unfold rowMean gram
  rw [mean_comm]
  congr 1; funext a
  exact mean_const_mul _ _

/-- **Signed row mean of `B`.** If `|Z| ≤ 1` and `|E_j Z_{ja}| ≤ R` outside a set `bad`
of free tuples, then `|m_i| ≤ R + |bad| / |α|`. In the paper `bad` is the set of tuples
with a repetition (`|bad|/|α| ≤ choose(r-1,2)/n`) and `R = R_{r-1}`. -/
theorem abs_rowMean_gram_le [Nonempty α] (Z : ι → α → ℝ) (hZ : ∀ i a, |Z i a| ≤ 1)
    (bad : Finset α) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ a, a ∉ bad → |mean (fun j => Z j a)| ≤ R) (i : ι) :
    |rowMean (gram Z) i| ≤ R + (bad.card : ℝ) / Fintype.card α := by
  classical
  rw [rowMean_gram]
  refine (abs_mean_le _).trans ?_
  have hμ : ∀ a, |mean (fun j => Z j a)| ≤ 1 := fun a =>
    (abs_mean_le _).trans <| (mean_le_mean fun j => hZ j a).trans (by
      by_cases h : Nonempty ι
      · exact (mean_const (Ω := ι) 1).le
      · simp only [mean, not_nonempty_iff.1 h, Fintype.card_eq_zero, Nat.cast_zero,
          div_zero]; norm_num)
  calc mean (fun a => |Z i a * mean (fun j => Z j a)|)
      ≤ mean (fun a => R + (if a ∈ bad then (1 : ℝ) else 0)) := by
        refine mean_le_mean fun a => ?_
        rw [abs_mul]
        have h1 : |Z i a| * |mean (fun j => Z j a)| ≤ |mean (fun j => Z j a)| :=
          mul_le_of_le_one_left (abs_nonneg _) (hZ i a)
        refine h1.trans ?_
        by_cases ha : a ∈ bad
        · simp only [ha, if_true]; linarith [hμ a]
        · simp only [ha, if_false, add_zero]; exact hR a ha
    _ = R + (bad.card : ℝ) / Fintype.card α := by
        rw [mean_add, mean_const, mean_indicator]

/-- **Combined global estimate.** For `B = gram Z`, `H = opGram Z A` with `A ≥ 0`,
`poin` with `c ≥ 0`, `|Z| ≤ 1` and the incoming-mean bound `R` off `bad`, any drift value
`D` obeying the drift hypothesis satisfies `4 c V - 4 c (R + |bad|/|α|)² - ε ≤ D`. -/
theorem sqMean_gram_drift_lower [Nonempty ι] [Nonempty α] (Z : ι → α → ℝ)
    {A : (α → ℝ) →ₗ[ℝ] (α → ℝ)} (hA : ∀ f, 0 ≤ inner f (A f))
    {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hc : 0 ≤ c) (hK : Poincare K c)
    (hZ : ∀ i a, |Z i a| ≤ 1) (bad : Finset α) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ a, a ∉ bad → |mean (fun j => Z j a)| ≤ R) {D ε : ℝ}
    (hD : 2 * mean (fun i => mean (fun j =>
          gram Z i j * (leftAct K (gram Z) i j + rightAct K (gram Z) i j))) +
        4 * mean (fun i => mean (fun j => gram Z i j * opGram Z A i j)) - ε ≤ D) :
    4 * c * sqMean (gram Z) - 4 * c * (R + (bad.card : ℝ) / Fintype.card α) ^ 2 - ε ≤ D :=
  sqMean_drift_lower_of_rowMean_le hc hK (gram_symm Z) (mean_gram_mul_opGram_nonneg Z hA)
    (abs_rowMean_gram_le Z hZ bad hR0 hR) hD

end RowMean

end

end RHM.Parts.P20S2
