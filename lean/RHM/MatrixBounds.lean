import RHM.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Finite matrix-norm lemmas on seats (ticket RHM-22).

Everything is stated with the *counting* inner product `cdot u v = ∑ i, u i * v i`
on a finite index type (seats), not with the normalized vertex average `RHM.inner`.
A norm bound `K` for a real matrix `M` is expressed by the bilinear estimate
`|uᵀ M v| ≤ K ‖u‖ ‖v‖`, which is equivalent to `‖M‖ ≤ K` for the ℓ² operator norm.
No spectral theorem is used. -/
namespace RHM.MatrixBounds

open Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Counting inner product on seats. -/
def cdot (u v : ι → ℝ) : ℝ := ∑ i, u i * v i

/-- Counting squared norm on seats. -/
def csq (u : ι → ℝ) : ℝ := cdot u u

/-- Bilinear form `uᵀ M v` with counting sums. -/
def bilin (M : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * M i j * v j

/-- `K` bounds the ℓ² operator norm of `M` (counting inner products). -/
def NormBound (M : Matrix ι κ ℝ) (K : ℝ) : Prop :=
  ∀ u v, |bilin M u v| ≤ K * √(csq u) * √(csq v)

/-- Absolute row sum. -/
def rowAbsSum (M : Matrix ι κ ℝ) (i : ι) : ℝ := ∑ j, |M i j|

/-- Absolute column sum. -/
def colAbsSum (M : Matrix ι κ ℝ) (j : κ) : ℝ := ∑ i, |M i j|

/-- `(Uv)_i = ∑_j U i j v j`. -/
def apply (U : Matrix ι κ ℝ) (v : κ → ℝ) : ι → ℝ := fun i => ∑ j, U i j * v j

/-- Ordered four-cycle sum `∑ U_{i₁i₂}U_{i₂i₃}U_{i₃i₄}U_{i₄i₁}`; the indices need not
be distinct. -/
def traceFour (U : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, U i j * U j k * U k l * U l i

/-- Gram matrix `UᵀU`. -/
def gram (U : Matrix ι κ ℝ) : Matrix κ κ ℝ := fun a b => ∑ i, U i a * U i b

/-- Real symmetry, as plain entries. -/
def IsSymm (U : Matrix ι ι ℝ) : Prop := ∀ i j, U i j = U j i

/-! ### Basic facts on the counting inner product -/

theorem csq_nonneg (u : ι → ℝ) : 0 ≤ csq u :=
  sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- The normalized inner product of `RHM.Basic` is the counting one divided by the
number of points. The two must not be confused when transporting estimates. -/
theorem inner_eq_cdot_div {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    RHM.inner f g = cdot f g / Fintype.card Ω := rfl

/-- Cauchy–Schwarz for the counting inner product. -/
theorem abs_cdot_le (u v : ι → ℝ) : |cdot u v| ≤ √(csq u) * √(csq v) := by
  rw [← Real.sqrt_mul (csq_nonneg u)]
  apply Real.abs_le_sqrt
  simpa [cdot, csq, sq] using sum_mul_sq_le_sq_mul_sq univ u v

/-- Weighted Cauchy–Schwarz with nonnegative weights, without square roots in the
statement. -/
theorem weighted_cs {α : Type*} (s : Finset α) (w a b : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * a x * b x) ^ 2 ≤
      (∑ x ∈ s, w x * a x ^ 2) * ∑ x ∈ s, w x * b x ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun x => √(w x) * a x) (fun x => √(w x) * b x)
  have e1 : ∀ x ∈ s, √(w x) * a x * (√(w x) * b x) = w x * a x * b x := by
    intro x hx
    have := Real.mul_self_sqrt (hw x hx)
    linear_combination a x * b x * this
  have e2 : ∀ x ∈ s, (√(w x) * a x) ^ 2 = w x * a x ^ 2 := by
    intro x hx; rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have e3 : ∀ x ∈ s, (√(w x) * b x) ^ 2 = w x * b x ^ 2 := by
    intro x hx; rw [mul_pow, Real.sq_sqrt (hw x hx)]
  rwa [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h

/-! ### Schur test: rectangular, not necessarily symmetric -/

/-- Squared Schur test: `(uᵀMv)² ≤ R C ‖u‖² ‖v‖²` when every absolute row sum is at
most `R` and every absolute column sum at most `C`. -/
theorem schur_sq (M : Matrix ι κ ℝ) {R C : ℝ}
    (hR : ∀ i, rowAbsSum M i ≤ R) (hC : ∀ j, colAbsSum M j ≤ C)
    (u : ι → ℝ) (v : κ → ℝ) :
    bilin M u v ^ 2 ≤ (R * C) * csq u * csq v := by
  classical
  -- work over the product index
  set w : ι × κ → ℝ := fun x => |M x.1 x.2|
  have hw : ∀ x ∈ (univ : Finset (ι × κ)), 0 ≤ w x := fun x _ => abs_nonneg _
  have habs : |bilin M u v| ≤ ∑ x : ι × κ, w x * |u x.1| * |v x.2| := by
    unfold bilin
    rw [← Finset.sum_product' (f := fun i j => u i * M i j * v j)]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun x _ => ?_
    simp only [w, abs_mul]; ring
  have hcs := weighted_cs univ w (fun x => |u x.1|) (fun x => |v x.2|) hw
  have hU : ∑ x : ι × κ, w x * |u x.1| ^ 2 ≤ R * csq u := by
    rw [Fintype.sum_prod_type]
    simp only [w, sq_abs]
    calc ∑ i, ∑ j, |M i j| * u i ^ 2 = ∑ i, rowAbsSum M i * (u i * u i) := by
            refine sum_congr rfl fun i _ => ?_
            rw [rowAbsSum, sum_mul]; refine sum_congr rfl fun j _ => ?_; ring
      _ ≤ ∑ i, R * (u i * u i) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hR i) (mul_self_nonneg _)
      _ = R * csq u := by rw [csq, cdot, mul_sum]
  have hV : ∑ x : ι × κ, w x * |v x.2| ^ 2 ≤ C * csq v := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [w, sq_abs]
    calc ∑ j, ∑ i, |M i j| * v j ^ 2 = ∑ j, colAbsSum M j * (v j * v j) := by
            refine sum_congr rfl fun j _ => ?_
            rw [colAbsSum, sum_mul]; refine sum_congr rfl fun i _ => ?_; ring
      _ ≤ ∑ j, C * (v j * v j) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC j) (mul_self_nonneg _)
      _ = C * csq v := by rw [csq, cdot, mul_sum]
  have hUn : 0 ≤ ∑ x : ι × κ, w x * |u x.1| ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hVn : 0 ≤ ∑ x : ι × κ, w x * |v x.2| ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hSn : 0 ≤ ∑ x : ι × κ, w x * |u x.1| * |v x.2| :=
    sum_nonneg fun x _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  calc bilin M u v ^ 2 = |bilin M u v| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ x : ι × κ, w x * |u x.1| * |v x.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (∑ x : ι × κ, w x * |u x.1| ^ 2) * ∑ x : ι × κ, w x * |v x.2| ^ 2 := hcs
    _ ≤ (R * csq u) * (C * csq v) := mul_le_mul hU hV hVn (hUn.trans hU)
    _ = (R * C) * csq u * csq v := by ring

/-- From a squared bilinear bound to a `NormBound`. -/
theorem normBound_of_sq (M : Matrix ι κ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u v, bilin M u v ^ 2 ≤ K ^ 2 * csq u * csq v) : NormBound M K := by
  intro u v
  have e : K * √(csq u) * √(csq v) = √(K ^ 2 * csq u * csq v) := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg K) (csq_nonneg u)),
      Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
  rw [e]; exact Real.abs_le_sqrt (h u v)

/-- **Schur test.** For any real rectangular matrix, the ℓ² operator norm is at most
`√(R C)`, with `R` the maximal absolute row sum and `C` the maximal absolute column
sum. Symmetry is not assumed. -/
theorem schur (M : Matrix ι κ ℝ) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : ∀ i, rowAbsSum M i ≤ R) (hC : ∀ j, colAbsSum M j ≤ C) :
    NormBound M (√(R * C)) := by
  apply normBound_of_sq M (Real.sqrt_nonneg _)
  intro u v
  rw [Real.sq_sqrt (mul_nonneg hR0 hC0)]
  exact schur_sq M hR hC u v

/-- Real symmetric matrices: the operator norm is at most the maximal absolute row sum. -/
theorem symm_rowAbsSum (U : Matrix ι ι ℝ) (hU : IsSymm U) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, rowAbsSum U i ≤ R) : NormBound U R := by
  have hC : ∀ j, colAbsSum U j ≤ R := by
    intro j
    have : colAbsSum U j = rowAbsSum U j := by
      unfold colAbsSum rowAbsSum
      exact sum_congr rfl fun i _ => by rw [hU i j]
    rw [this]; exact hR j
  have := schur U hR0 hR0 hR hC
  rwa [Real.sqrt_mul_self hR0] at this

/-- Schur test by support counts: entries bounded by `c`, at most `a` nonzero entries in
each row and at most `b` in each column. Used for exceptional seat matrices, e.g. `a`
of order `r² q` and `b ≤ N`, giving a norm `O(√(qN))`. -/
theorem schur_count (M : Matrix ι κ ℝ) {c a b : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c)
    (ha : ∀ i, ((univ.filter fun j => M i j ≠ 0).card : ℝ) ≤ a)
    (hb : ∀ j, ((univ.filter fun i => M i j ≠ 0).card : ℝ) ≤ b) :
    NormBound M (c * √(a * b)) := by
  classical
  have key : ∀ (s : Finset κ) (f : κ → ℝ), (∀ j, |f j| ≤ c) →
      ∑ j ∈ s, |f j| ≤ c * ((s.filter fun j => f j ≠ 0).card : ℝ) := by
    intro s f hf
    rw [← sum_filter_add_sum_filter_not s (fun j => f j ≠ 0)]
    have h0 : ∑ j ∈ s.filter (fun j => ¬ f j ≠ 0), |f j| = 0 :=
      sum_eq_zero fun j hj => by
        simp only [mem_filter, not_not] at hj; simp [hj.2]
    rw [h0, add_zero, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j _ => hf j
  have key' : ∀ (s : Finset ι) (f : ι → ℝ), (∀ i, |f i| ≤ c) →
      ∑ i ∈ s, |f i| ≤ c * ((s.filter fun i => f i ≠ 0).card : ℝ) := by
    intro s f hf
    rw [← sum_filter_add_sum_filter_not s (fun i => f i ≠ 0)]
    have h0 : ∑ i ∈ s.filter (fun i => ¬ f i ≠ 0), |f i| = 0 :=
      sum_eq_zero fun i hi => by
        simp only [mem_filter, not_not] at hi; simp [hi.2]
    rw [h0, add_zero, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => hf i
  have hR : ∀ i, rowAbsSum M i ≤ c * a := fun i =>
    (key univ (M i) (hM i)).trans (mul_le_mul_of_nonneg_left (ha i) hc)
  have hC : ∀ j, colAbsSum M j ≤ c * b := fun j =>
    (key' univ (fun i => M i j) (fun i => hM i j)).trans (mul_le_mul_of_nonneg_left (hb j) hc)
  by_cases hι : IsEmpty ι
  · intro u v
    have : bilin M u v = 0 := by simp [bilin]
    rw [this, abs_zero]
    have : csq u = 0 := by simp [csq, cdot]
    simp [this]
  by_cases hκ : IsEmpty κ
  · intro u v
    have : bilin M u v = 0 := by simp [bilin]
    rw [this, abs_zero]
    have : csq v = 0 := by simp [csq, cdot]
    simp [this]
  rw [not_isEmpty_iff] at hι hκ
  obtain ⟨i0⟩ := hι
  obtain ⟨j0⟩ := hκ
  have ha0 : 0 ≤ a := (Nat.cast_nonneg _).trans (ha i0)
  have hb0 : 0 ≤ b := (Nat.cast_nonneg _).trans (hb j0)
  have := schur M (mul_nonneg hc ha0) (mul_nonneg hc hb0) hR hC
  have e : √(c * a * (c * b)) = c * √(a * b) := by
    rw [show c * a * (c * b) = (c * c) * (a * b) by ring,
      Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]
  rwa [e] at this

/-! ### Bilinear consequences of a norm bound -/

theorem NormBound.mono {M : Matrix ι κ ℝ} {K K' : ℝ} (h : NormBound M K) (hKK : K ≤ K') :
    NormBound M K' := fun u v =>
  (h u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Polarized bilinear error: `|uᵀMv| ≤ K (‖u‖² + ‖v‖²)/2`. This is the form used for
the shared-block error `‖G^R‖(‖u_a‖² + ‖u_{a'}‖²)/2`. -/
theorem NormBound.bilin_le_half {M : Matrix ι κ ℝ} {K : ℝ} (h : NormBound M K)
    (hK : 0 ≤ K) (u : ι → ℝ) (v : κ → ℝ) :
    |bilin M u v| ≤ K * (csq u + csq v) / 2 := by
  have h1 := h u v
  have hu := Real.sq_sqrt (csq_nonneg u)
  have hv := Real.sq_sqrt (csq_nonneg v)
  have amgm : √(csq u) * √(csq v) ≤ (csq u + csq v) / 2 := by
    nlinarith [sq_nonneg (√(csq u) - √(csq v))]
  calc |bilin M u v| ≤ K * √(csq u) * √(csq v) := h1
    _ = K * (√(csq u) * √(csq v)) := by ring
    _ ≤ K * ((csq u + csq v) / 2) := mul_le_mul_of_nonneg_left amgm hK
    _ = K * (csq u + csq v) / 2 := by ring

/-- Quadratic forms: `|uᵀMu| ≤ K ‖u‖²`. -/
theorem NormBound.quad_le {M : Matrix ι ι ℝ} {K : ℝ} (h : NormBound M K) (u : ι → ℝ) :
    |bilin M u u| ≤ K * csq u := by
  have := h u u
  rwa [mul_assoc, Real.mul_self_sqrt (csq_nonneg u)] at this

/-- Norm bounds add. -/
theorem NormBound.add {M M' : Matrix ι κ ℝ} {K K' : ℝ} (h : NormBound M K)
    (h' : NormBound M' K') : NormBound (M + M') (K + K') := by
  intro u v
  have e : bilin (M + M') u v = bilin M u v + bilin M' u v := by
    simp only [bilin, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
  rw [e]
  calc |bilin M u v + bilin M' u v| ≤ |bilin M u v| + |bilin M' u v| := abs_add _ _
    _ ≤ K * √(csq u) * √(csq v) + K' * √(csq u) * √(csq v) := add_le_add (h u v) (h' u v)
    _ = (K + K') * √(csq u) * √(csq v) := by ring

/-! ### Fourth trace bound for real symmetric matrices -/

theorem bilin_eq_cdot_apply (U : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    bilin U u v = cdot u (apply U v) := by
  simp only [bilin, cdot, apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem csq_apply_eq (U : Matrix ι κ ℝ) (v : κ → ℝ) :
    csq (apply U v) = bilin (gram U) v v := by
  simp only [csq, cdot, apply, bilin, gram, sum_mul_sum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

/-- Frobenius bound for quadratic forms, any real square matrix. -/
theorem bilin_sq_le_frobenius (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    bilin W v v ^ 2 ≤ (∑ i, ∑ j, W i j ^ 2) * csq v ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun x => W x.1 x.2)
    (fun x => v x.1 * v x.2)
  have e1 : bilin W v v = ∑ x : ι × ι, W x.1 x.2 * (v x.1 * v x.2) := by
    rw [Fintype.sum_prod_type]; unfold bilin
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ x : ι × ι, (v x.1 * v x.2) ^ 2 = csq v ^ 2 := by
    rw [Fintype.sum_prod_type, csq, cdot, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e1, ← e2, ← Fintype.sum_prod_type' (f := fun i j => W i j ^ 2)]
  exact h

/-- For symmetric `U`, the fourth-cycle sum equals the squared Frobenius norm of `UᵀU`. -/
theorem traceFour_eq_gram_sq (U : Matrix ι ι ℝ) (hU : IsSymm U) :
    traceFour U = ∑ a, ∑ b, gram U a b ^ 2 := by
  unfold traceFour gram
  refine sum_congr rfl fun i _ => ?_
  -- ∑ j ∑ k ∑ l U i j U j k U k l U l i = ∑ k (∑ j U j i U j k)^2
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [hU i j, hU k l]; ring

theorem traceFour_nonneg (U : Matrix ι ι ℝ) (hU : IsSymm U) : 0 ≤ traceFour U := by
  rw [traceFour_eq_gram_sq U hU]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The ordered four-cycle sum is Mathlib's `trace (U⁴)`. -/
theorem traceFour_eq_trace (U : Matrix ι ι ℝ) :
    traceFour U = Matrix.trace (U * U * U * U) := by
  have rev : ∀ f : ι → ι → ι → ℝ,
      ∑ j, ∑ k, ∑ l, f j k l = ∑ l, ∑ k, ∑ j, f j k l := by
    intro f
    rw [sum_comm]
    rw [show (∑ k, ∑ j, ∑ l, f j k l) = ∑ k, ∑ l, ∑ j, f j k l from
      sum_congr rfl fun k _ => sum_comm]
    exact sum_comm
  simp only [traceFour, Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun i _ => rev _

/-- `‖Uv‖² ≤ √(tr U⁴) ‖v‖²` for real symmetric `U`. -/
theorem csq_apply_le (U : Matrix ι ι ℝ) (hU : IsSymm U) (v : ι → ℝ) :
    csq (apply U v) ≤ √(traceFour U) * csq v := by
  rw [csq_apply_eq]
  have h := bilin_sq_le_frobenius (gram U) v
  rw [← traceFour_eq_gram_sq U hU] at h
  have e : √(traceFour U) * csq v = √(traceFour U * csq v ^ 2) := by
    rw [Real.sqrt_mul (traceFour_nonneg U hU), Real.sqrt_sq (csq_nonneg v)]
  rw [e]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- **Fourth trace bound.** For a real symmetric matrix, `‖U‖ ≤ (tr U⁴)^{1/4}`. -/
theorem normBound_traceFour (U : Matrix ι ι ℝ) (hU : IsSymm U) :
    NormBound U (√(√(traceFour U))) := by
  intro u v
  rw [bilin_eq_cdot_apply]
  refine (abs_cdot_le u (apply U v)).trans ?_
  have h1 : √(csq (apply U v)) ≤ √(√(traceFour U)) * √(csq v) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (csq_apply_le U hU v)
  calc √(csq u) * √(csq (apply U v)) ≤ √(csq u) * (√(√(traceFour U)) * √(csq v)) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = √(√(traceFour U)) * √(csq u) * √(csq v) := by ring

/-- Maximum over a family before the fourth root: a common trace bound `T` for every
member gives the common norm bound `T^{1/4}`. The index `ρ` stands for the roots `R`. -/
theorem normBound_of_traceFour_le {ρ : Type*} (G : ρ → Matrix ι ι ℝ)
    (hG : ∀ R, IsSymm (G R)) {T : ℝ} (hT : ∀ R, traceFour (G R) ≤ T) (R : ρ) :
    NormBound (G R) (√(√T)) :=
  (normBound_traceFour (G R) (hG R)).mono
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hT R)))

/-! ### Fourth root and weighted averages -/

/-- Jensen for the square root under a finite probability law. -/
theorem weighted_sqrt_le {α : Type*} (s : Finset α) (w Z : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) (hZ : ∀ x ∈ s, 0 ≤ Z x) :
    ∑ x ∈ s, w x * √(Z x) ≤ √(∑ x ∈ s, w x * Z x) := by
  have h := weighted_cs s w (fun _ => 1) (fun x => √(Z x)) hw
  simp only [one_pow, mul_one] at h
  rw [hw1, one_mul] at h
  have e : ∑ x ∈ s, w x * √(Z x) ^ 2 = ∑ x ∈ s, w x * Z x :=
    sum_congr rfl fun x hx => by rw [Real.sq_sqrt (hZ x hx)]
  rw [e] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- Jensen for the fourth root: `E Z^{1/4} ≤ (E Z)^{1/4}` for a finite probability law
and nonnegative `Z`. Apply it after taking, in each state, the maximum over roots. -/
theorem weighted_fourth_root_le {α : Type*} (s : Finset α) (w Z : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) (hZ : ∀ x ∈ s, 0 ≤ Z x) :
    ∑ x ∈ s, w x * √(√(Z x)) ≤ √(√(∑ x ∈ s, w x * Z x)) := by
  refine (weighted_sqrt_le s w (fun x => √(Z x)) hw hw1
    (fun x _ => Real.sqrt_nonneg _)).trans ?_
  exact Real.sqrt_le_sqrt (weighted_sqrt_le s w Z hw hw1 hZ)

end
end RHM.MatrixBounds
