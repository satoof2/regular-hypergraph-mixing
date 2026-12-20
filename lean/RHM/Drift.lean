import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import RHM.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field

import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite algebra behind the weighted drift estimate. Rates and weights are kept
explicit, so these statements also apply to a multigraph of proposals. -/
namespace RHM.Drift

/-- The logarithmic loss from polynomially many observables vanishes at
the softmax scale. -/
theorem log_over_sqrt_tendsto :
    Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

theorem log_power_over_sqrt_tendsto (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ => Real.log ((n : ℝ) ^ k) / (n : ℝ) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
  simpa [Real.log_pow, mul_div_assoc] using
    (log_over_sqrt_tendsto.const_mul (k : ℝ))

/-- A polynomial upper bound on the number of observables suffices. -/
theorem polynomial_card_log_over_sqrt_tendsto (M : ℕ → ℕ) (k : ℕ)
    (hMpos : ∀ n, 1 ≤ M n)
    (hMbound : ∀ n, M n ≤ (n + 1) ^ k) :
    Filter.Tendsto
      (fun n : ℕ => Real.log (M n : ℝ) /
        ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
  have hlim := (log_power_over_sqrt_tendsto k).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim' : Filter.Tendsto
      (fun n : ℕ => Real.log ((((n + 1 : ℕ) : ℝ) ^ k)) /
        ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) := by
    exact hlim
  apply squeeze_zero (g := fun n : ℕ =>
    Real.log ((((n + 1 : ℕ) : ℝ) ^ k)) /
      ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
  · intro n
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast hMpos n)
    · positivity
  · intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (by exact_mod_cast hMpos n)
    exact_mod_cast hMbound n
  · exact hlim'

/-- Uniform quadratic remainder for a small exponential step. -/
theorem exp_remainder_small (z : ℝ) (hz : |z| ≤ 1) :
    |1 - Real.exp (-z) - z| ≤ z ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -z) (by simpa using hz)
  have he : 1 - Real.exp (-z) - z = -(Real.exp (-z) - 1 - -z) := by ring
  rw [he, abs_neg]
  simpa using h

/-- One move of the exponential generator, with the positive Laplacian sign. -/
theorem exp_step_error (lam d : ℝ) (hlam : 0 < lam)
    (hsmall : |lam * d| ≤ 1) :
    |(1 - Real.exp (-(lam * d))) / lam - d| ≤ lam * d ^ 2 := by
  have h := exp_remainder_small (lam * d) hsmall
  have he : (1 - Real.exp (-(lam * d))) / lam - d =
      (1 - Real.exp (-(lam * d)) - lam * d) / lam := by
    field_simp

  rw [he, abs_div, abs_of_pos hlam]
  apply (div_le_iff₀ hlam).2
  nlinarith [sq_nonneg d]

/-- Summed Taylor error for a finite list of outgoing proposals. -/
theorem exp_step_error_sum {E : Type*} (s : Finset E) (c d : E → ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (hc : ∀ e ∈ s, 0 ≤ c e)
    (hsmall : ∀ e ∈ s, |lam * d e| ≤ 1) :
    |∑ e ∈ s, c e * ((1 - Real.exp (-(lam * d e))) / lam - d e)| ≤
      lam * ∑ e ∈ s, c e * (d e) ^ 2 := by
  calc
    _ ≤ ∑ e ∈ s, |c e * ((1 - Real.exp (-(lam * d e))) / lam - d e)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ s, lam * (c e * (d e) ^ 2) := by
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul, abs_of_nonneg (hc e he)]
      have h := exp_step_error lam (d e) hlam (hsmall e he)
      nlinarith [mul_nonneg (hc e he) (sub_nonneg.mpr h)]
    _ = _ := by rw [Finset.mul_sum]

/-- The quadratic proposal sum is controlled by total absolute variation. -/
theorem square_sum_le_variation {E : Type*} (s : Finset E)
    (c d : E → ℝ) (delta V : ℝ)
    (hdelta : 0 ≤ delta)
    (hc : ∀ e ∈ s, 0 ≤ c e)
    (hd : ∀ e ∈ s, |d e| ≤ delta)
    (hV : ∑ e ∈ s, c e * |d e| ≤ V) :
    ∑ e ∈ s, c e * (d e) ^ 2 ≤ delta * V := by
  have h : (∑ e ∈ s, c e * (d e) ^ 2) ≤
      ∑ e ∈ s, delta * (c e * |d e|) := by
    apply Finset.sum_le_sum
    intro e he
    have habs := abs_nonneg (d e)
    have hsq : (d e) ^ 2 ≤ delta * |d e| := by
      simpa [sq_abs, pow_two] using (mul_le_mul_of_nonneg_right (hd e he) habs)
    nlinarith [mul_nonneg (hc e he) (sub_nonneg.mpr hsq)]
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left hV hdelta)

/-- Removing proposals costs their total rate times the maximal change. -/
theorem deletion_error {E : Type*} (s : Finset E) (c c' d : E → ℝ)
    (delta D : ℝ) (hdelta : 0 ≤ delta)
    (hcc' : ∀ e ∈ s, c' e ≤ c e)
    (hd : ∀ e ∈ s, |d e| ≤ delta)
    (hD : ∑ e ∈ s, (c e - c' e) ≤ D) :
    |(∑ e ∈ s, c' e * d e) - ∑ e ∈ s, c e * d e| ≤ delta * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ s, |c' e * d e - c e * d e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ s, delta * (c e - c' e) := by
      apply Finset.sum_le_sum
      intro e he
      have hrate : 0 ≤ c e - c' e := sub_nonneg.mpr (hcc' e he)
      have hmul := mul_le_mul_of_nonneg_left (hd e he) hrate
      have heq : c' e * d e - c e * d e = -(c e - c' e) * d e := by ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg hrate]
      nlinarith
    _ = delta * ∑ e ∈ s, (c e - c' e) := by rw [Finset.mul_sum]
    _ ≤ delta * D := mul_le_mul_of_nonneg_left hD hdelta

/-- Pointwise comparison of the exponential and linear generators, including
deleted proposals. The sharper factor `exp(lam*delta)/2` can replace this
quadratic remainder when a global Taylor bound is available. -/
theorem local_generator_error {E : Type*} (s : Finset E)
    (c c' d : E → ℝ) (lam delta V D : ℝ)
    (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    (hc' : ∀ e ∈ s, 0 ≤ c' e)
    (hcc' : ∀ e ∈ s, c' e ≤ c e)
    (hd : ∀ e ∈ s, |d e| ≤ delta)
    (hsmall : ∀ e ∈ s, |lam * d e| ≤ 1)
    (hV : ∑ e ∈ s, c' e * |d e| ≤ V)
    (hD : ∑ e ∈ s, (c e - c' e) ≤ D) :
    |(∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
      ∑ e ∈ s, c e * d e| ≤ lam * delta * V + delta * D := by
  have hstep := exp_step_error_sum s c' d lam hlam hc' hsmall
  have hsq := square_sum_le_variation s c' d delta V hdelta hc' hd hV
  have hdel := deletion_error s c c' d delta D hdelta hcc' hd hD
  have hfirst : |(∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
      ∑ e ∈ s, c' e * d e| ≤ lam * delta * V := by
    have heq : (∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
        ∑ e ∈ s, c' e * d e =
        ∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam - d e) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e he
      ring
    rw [heq]
    calc
      _ ≤ lam * ∑ e ∈ s, c' e * (d e) ^ 2 := hstep
      _ ≤ lam * (delta * V) := mul_le_mul_of_nonneg_left hsq hlam.le
      _ = lam * delta * V := by ring
  have htri := abs_add_le
    ((∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
      ∑ e ∈ s, c' e * d e)
    ((∑ e ∈ s, c' e * d e) - ∑ e ∈ s, c e * d e)
  have heq : (∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
      ∑ e ∈ s, c e * d e =
      ((∑ e ∈ s, c' e * ((1 - Real.exp (-(lam * d e))) / lam)) -
      ∑ e ∈ s, c' e * d e) +
      ((∑ e ∈ s, c' e * d e) - ∑ e ∈ s, c e * d e) := by ring
  rw [heq]
  linarith

/-- Entropy bound in the form needed for a finite softmax: the uniform
probability vector has nonnegative relative entropy. -/
theorem entropy_uniform {I : Type*} (s : Finset I) (p : I → ℝ)
    (c : ℝ) (hc : 0 < c) (hp : ∀ i ∈ s, 0 < p i)
    (hsum : ∑ i ∈ s, p i = 1) (hcard : c * (s.card : ℝ) = 1) :
    ∑ i ∈ s, p i * Real.log (c / p i) ≤ 0 := by
  have hi : ∀ i ∈ s, p i * Real.log (c / p i) ≤ c - p i := by
    intro i his
    have hpi := hp i his
    have hlog := Real.log_le_sub_one_of_pos (div_pos hc hpi)
    have hm := mul_le_mul_of_nonneg_left hlog hpi.le
    have he : p i * (c / p i - 1) = c - p i := by field_simp
    exact he ▸ hm
  calc
    ∑ i ∈ s, p i * Real.log (c / p i) ≤ ∑ i ∈ s, (c - p i) := Finset.sum_le_sum hi
    _ = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [hcard]

/-- Entropy gives the softmax deficit once the exponential weights have
been identified. This formulation is also useful for other Gibbs weights. -/
theorem softmax_deficit_from_log {I : Type*} (s : Finset I)
    (p Y : I → ℝ) (c lam R logW : ℝ) (hc : 0 < c) (hlam : 0 < lam)
    (hp : ∀ i ∈ s, 0 < p i) (hsum : ∑ i ∈ s, p i = 1)
    (hcard : c * (s.card : ℝ) = 1)
    (hlogc : Real.log c = -Real.log (s.card : ℝ))
    (hlogp : ∀ i ∈ s, Real.log (p i) = lam * Y i - logW)
    (hY : ∀ i ∈ s, Y i ≤ R)
    (hmax : lam * R ≤ logW) :
    0 ≤ R - ∑ i ∈ s, p i * Y i ∧
      R - ∑ i ∈ s, p i * Y i ≤ Real.log (s.card : ℝ) / lam := by
  have he := entropy_uniform s p c hc hp hsum hcard
  have hid : (∑ i ∈ s, p i * Real.log (c / p i)) =
      -Real.log (s.card : ℝ) - lam * (∑ i ∈ s, p i * Y i) + logW := by
    calc
      (∑ i ∈ s, p i * Real.log (c / p i)) =
          ∑ i ∈ s, p i * (Real.log c - Real.log (p i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Real.log_div hc.ne' (hp i hi).ne']
      _ = ∑ i ∈ s, (p i * (-Real.log (s.card : ℝ)) -
          p i * (lam * Y i - logW)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hlogc, hlogp i hi]
            ring
      _ = _ := by
        have ht : ∀ i ∈ s, p i * (-Real.log (s.card : ℝ)) -
            p i * (lam * Y i - logW) =
            -Real.log (s.card : ℝ) * p i -
              lam * (p i * Y i) + logW * p i := by
          intro i hi; ring
        have hsumt := Finset.sum_congr rfl ht
        rw [hsumt]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum]
        ring
  constructor
  · have hw : (∑ i ∈ s, p i * Y i) ≤ ∑ i ∈ s, p i * R := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hY i hi) (hp i hi).le
    simp only [← Finset.sum_mul] at hw
    rw [hsum] at hw
    linarith
  · apply (le_div_iff₀ hlam).2
    nlinarith [he, hid, hmax]

/-- The logarithmic identities for the weights of an actual finite softmax. -/
theorem softmax_weights {I : Type*} (s : Finset I) (Y : I → ℝ)
    (lam W : ℝ) (hW : 0 < W) (hdef : W = ∑ i ∈ s, Real.exp (lam * Y i)) :
    (∀ i ∈ s, 0 < Real.exp (lam * Y i) / W) ∧
    (∑ i ∈ s, Real.exp (lam * Y i) / W = 1) ∧
    (∀ i ∈ s, Real.log (Real.exp (lam * Y i) / W) =
      lam * Y i - Real.log W) := by
  constructor
  · intro i hi
    exact div_pos (Real.exp_pos _) hW
  constructor
  · rw [← Finset.sum_div, ← hdef, div_self hW.ne']
  · intro i hi
    rw [Real.log_div (Real.exp_ne_zero _) hW.ne', Real.log_exp]

/-- The exponential sum dominates the exponential of any listed value. -/
theorem log_sum_exp_ge {I : Type*} (s : Finset I) (Y : I → ℝ)
    (lam W : ℝ) (hW : 0 < W)
    (hdef : W = ∑ i ∈ s, Real.exp (lam * Y i))
    (i : I) (hi : i ∈ s) : lam * Y i ≤ Real.log W := by
  apply (Real.le_log_iff_exp_le hW).2
  rw [hdef]
  exact Finset.single_le_sum (s := s) (f := fun j => Real.exp (lam * Y j))
    (fun j hj => (Real.exp_pos _).le) hi

/-- Finite softmax controls the distance from a maximum. -/
theorem softmax_deficit {I : Type*} (s : Finset I) (Y : I → ℝ)
    (lam W R : ℝ) (hlam : 0 < lam) (hW : 0 < W)
    (hdef : W = ∑ i ∈ s, Real.exp (lam * Y i))
    (hY : ∀ i ∈ s, Y i ≤ R)
    (hR : ∃ i ∈ s, Y i = R) :
    0 ≤ R - ∑ i ∈ s, (Real.exp (lam * Y i) / W) * Y i ∧
    R - ∑ i ∈ s, (Real.exp (lam * Y i) / W) * Y i ≤
      Real.log (s.card : ℝ) / lam := by
  rcases hR with ⟨i, hi, hRi⟩
  have hcardpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hc : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.mpr hcardpos
  have hcard : (s.card : ℝ)⁻¹ * (s.card : ℝ) = 1 := inv_mul_cancel₀ hcardpos.ne'
  have hlogc : Real.log ((s.card : ℝ)⁻¹) = -Real.log (s.card : ℝ) :=
    Real.log_inv _
  have hw := softmax_weights s Y lam W hW hdef
  apply softmax_deficit_from_log s (fun i => Real.exp (lam * Y i) / W) Y
    ((s.card : ℝ)⁻¹) lam R (Real.log W) hc hlam hw.1 hw.2.1
    hcard hlogc hw.2.2 hY
  simpa [hRi] using log_sum_exp_ge s Y lam W hW hdef i hi

/-- The exact contribution of one unoriented reversible edge. -/
theorem edge_square (u v X Y : ℝ) (hX : X ≠ 0) (hY : Y ≠ 0) :
    (u - v) ^ 2 - (u ^ 2 * (1 - Y / X) + v ^ 2 * (1 - X / Y)) =
      X * Y * (u / X - v / Y) ^ 2 := by
  field_simp
  ring

/-- Ground-state inequality on one edge, with arbitrary nonnegative rate. -/
theorem edge_ground_state (w u v X Y : ℝ) (hw : 0 ≤ w)
    (hX : 0 < X) (hY : 0 < Y) :
    w * (u ^ 2 * (1 - Y / X) + v ^ 2 * (1 - X / Y)) ≤
      w * (u - v) ^ 2 := by
  rw [← sub_nonneg]
  have hs := edge_square u v X Y (ne_of_gt hX) (ne_of_gt hY)
  have hp : 0 ≤ X * Y * (u / X - v / Y) ^ 2 :=
    mul_nonneg (mul_nonneg hX.le hY.le) (sq_nonneg _)
  nlinarith [mul_nonneg hw hp]

/-- Sum of the edge inequalities; no normalization of the underlying measure. -/
theorem finite_ground_state {E : Type*} (s : Finset E)
    (w u v X Y : E → ℝ) (hw : ∀ e ∈ s, 0 ≤ w e)
    (hX : ∀ e ∈ s, 0 < X e) (hY : ∀ e ∈ s, 0 < Y e) :
    ∑ e ∈ s, w e * ((u e) ^ 2 * (1 - Y e / X e) +
      (v e) ^ 2 * (1 - X e / Y e)) ≤
    ∑ e ∈ s, w e * (u e - v e) ^ 2 := by
  apply Finset.sum_le_sum
  intro e he
  exact edge_ground_state (w e) (u e) (v e) (X e) (Y e)
    (hw e he) (hX e he) (hY e he)

open Real Filter Finset
noncomputable section

private lemma rise (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ g t) :
    MonotoneOn f (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · exact (show Continuous f from continuous_iff_continuousAt.mpr
      fun t => (h t).continuousAt).continuousOn
  · exact (show Differentiable ℝ f from fun t => (h t).differentiableAt).differentiableOn
  · intro t ht
    rw [(h t).deriv]
    exact hg t (interior_subset ht)

theorem exp_remainder_bound (z a : ℝ) (ha : |z| ≤ a) :
    exp z - 1 - z ≤ z^2 * exp a / 2 := by
  let k := z^2 * exp a
  let g := fun t : ℝ => t*k + z - exp (t*z)*z
  have dg : ∀ t, HasDerivAt g (k - exp (t*z)*z*z) t := by
    intro t
    have d := (hasDerivAt_id' t).mul_const z
    simpa [g] using ((((hasDerivAt_id' t).mul_const k).add_const z).sub
      (d.exp.mul_const z))
  have m := rise g _ dg (by
    intro t ht
    have h : t*z ≤ a := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ha)
    dsimp [k]
    nlinarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (sq_nonneg z)])
  let f := fun t : ℝ => t*t*(k/2) + t*z - exp (t*z)
  have df : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have d := (hasDerivAt_id' t).mul_const z
    convert ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (k/2)).add d).sub d.exp using 1
    dsimp [g]
    ring
  have mf := rise f g df (fun t ht => by
    simpa [g] using m (Set.left_mem_Icc.mpr zero_le_one) ht ht.1)
  have h := mf (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [f,k] at h
  linarith


variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]

def Z (l : ℝ) (Y : X → I → ℝ) (x : X) := ∑ i, exp (l * Y x i)

omit [Fintype X] in
lemma Zpos (l : ℝ) (Y : X → I → ℝ) (x : X) : 0 < Z l Y x :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def gen (c : Kernel X) (v : X → ℝ) (x : X) := ∑ y, c x y * (v x - v y)

lemma ground (μ v W : X → ℝ) (r : Kernel X) (hm : ∀ x, 0 ≤ μ x)
    (hr : ∀ x y, 0 ≤ r x y) (rev : ∀ x y, μ x*r x y = μ y*r y x)
    (hw : ∀ x, 0 < W x) :
    ∑ x, μ x*v x^2*(gen r W x/W x) ≤ ∑ x, μ x*v x*gen r v x := by
  let F := fun x y => μ x*r x y*(v x*(v x-v y)-v x^2*(1-W y/W x))
  have h : 0 ≤ ∑ x, ∑ y, (F x y + F y x) := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    dsimp [F]
    rw [← rev x y]
    linarith only [edge_ground_state _ (v x) (v y) _ _
      (mul_nonneg (hm x) (hr x y)) (hw x) (hw y)]
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun x y => F y x)] at h
  rw [← sub_nonneg, ← sum_sub_distrib]
  have he : ∀ x, μ x*v x*gen r v x - μ x*v x^2*(gen r W x/W x) = ∑ y, F x y := by
    intro x
    simp only [gen, sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hx := hw x
    dsimp [F]
    field_simp
    ring
  simp_rw [he]
  linarith only [h]


def cost (l δ V D : ℝ) := δ*D + l*exp (l*δ)*δ*V/2

lemma compare_exp (c r : Kernel X) (u : X → ℝ) (x : X)
    (l δ V D : ℝ) (hl : 0 < l) (hd : 0 ≤ δ)
    (hr : ∀ y, 0 ≤ r x y) (hc : ∀ y, r x y ≤ c x y)
    (hstep : ∀ y, 0 < c x y → |u x-u y| ≤ δ)
    (hv : ∑ y, c x y * |u x-u y| ≤ V)
    (hD : ∑ y, (c x y-r x y) ≤ D) :
    exp (l*u x)*(gen c u x - cost l δ V D) ≤
      gen r (fun y => exp (l*u y)) x / l := by
  let k := l*exp (l*δ)*δ/2
  have hk : 0 ≤ k := by unfold k; positivity
  have step : ∀ y, c x y*(u x-u y) ≤
      r x y*((1-exp (-(l*(u x-u y))))/l) +
      δ*(c x y-r x y) + k*(c x y*|u x-u y|) := by
    intro y
    by_cases hp : 0 < c x y
    · let d := u x-u y
      have ha : |d| ≤ δ := hstep y hp
      have ht := exp_remainder_bound (-(l*d)) (l*δ) (by
        rw [abs_neg, abs_mul, abs_of_pos hl]
        exact mul_le_mul_of_nonneg_left ha hl.le)
      have hs : d^2 ≤ δ*|d| := by
        simpa [pow_two] using mul_le_mul_of_nonneg_right ha (abs_nonneg d)
      have he : d - k*|d| ≤ (1-exp (-(l*d)))/l := by
        apply (le_div_iff₀ hl).2
        unfold k
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ l^2*exp (l*δ) by positivity)
        linear_combination ht + hh / 2
      change c x y*d ≤ r x y*((1-exp (-(l*d)))/l) + δ*(c x y-r x y) + k*(c x y*|d|)
      have h1 := mul_le_mul_of_nonneg_left he (hr y)
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self d).trans ha) (sub_nonneg.mpr (hc y))
      have h3 := mul_le_mul_of_nonneg_right (hc y) (mul_nonneg hk (abs_nonneg d))
      linear_combination h1 + h2 + h3
    · have hz : c x y = 0 := le_antisymm (le_of_not_gt hp) ((hr y).trans (hc y))
      have hz' := le_antisymm ((hc y).trans hz.le) (hr y)
      simp [hz,hz']
  have h := sum_le_sum (s := univ) (fun y _ => step y)
  simp only [sum_add_distrib, ← mul_sum] at h
  have aux : gen c u x - cost l δ V D ≤
      ∑ y, r x y*((1-exp (-(l*(u x-u y))))/l) := by
    have e : cost l δ V D = δ*D+k*V := by unfold cost k; ring
    rw [e]
    unfold gen
    linarith only [h, mul_le_mul_of_nonneg_left hD hd, mul_le_mul_of_nonneg_left hv hk]
  refine (mul_le_mul_of_nonneg_left aux (exp_pos _).le).trans_eq ?_
  rw [mul_sum, gen, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [show -(l*(u x-u y)) = l*u y-l*u x by ring, exp_sub]
  have hx := exp_pos (l*u x)
  field_simp
  ring


lemma pointwise (c r : Kernel X) (Y : X → I → ℝ) (x : X)
    (l δ V D b C R B : ℝ) (hl : 0 < l) (hd : 0 ≤ δ)
    (hr : ∀ y, 0 ≤ r x y) (hc : ∀ y, r x y ≤ c x y)
    (hstep : ∀ i y, 0 < c x y → |Y x i-Y y i| ≤ δ)
    (hv : ∀ i, ∑ y, c x y * |Y x i-Y y i| ≤ V)
    (hD : ∑ y, (c x y-r x y) ≤ D)
    (hm : ∀ i, Y x i ≤ R) (ha : ∃ i, Y x i = R)
    (dr : ∀ i, b*R-C*(R-Y x i)-B ≤ gen c (fun y => Y y i) x) :
    b*R ≤ |B| + (gen r (Z l Y) x / Z l Y x)/l +
      max C 0 * (log (Fintype.card I)/l) + cost l δ V D := by
  let p := fun i => exp (l*Y x i)/Z l Y x
  have hz := Zpos l Y x
  have hw := softmax_weights univ (Y x) l _ hz rfl
  have hp : ∑ i, p i = 1 := hw.2.1
  have hs := softmax_deficit univ (Y x) l _ R hl hz rfl (fun i _ => hm i) (by simpa)
  rw [card_univ] at hs
  have hcst := (mul_le_mul_of_nonneg_right (le_max_left C 0) hs.1).trans
    (mul_le_mul_of_nonneg_left hs.2 (le_max_right C 0))
  let A := b*R-C*R-B-cost l δ V D
  have hi : ∀ i, A*p i+C*(p i*Y x i) ≤
      gen r (fun y => exp (l*Y y i)) x / l / Z l Y x := by
    intro i
    apply (le_div_iff₀ hz).2
    refine le_trans ?_ (compare_exp c r (fun y => Y y i) x l δ V D hl hd hr hc
      (hstep i) (hv i) hD)
    dsimp [p,A]
    field_simp
    linear_combination exp (l*Y x i) * dr i
  have h := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp, ← sum_div, ← sum_div] at h
  have he : ∑ i, gen r (fun y => exp (l*Y y i)) x = gen r (Z l Y) x := by
    unfold gen Z
    rw [sum_comm]
    simp only [← mul_sum, sum_sub_distrib]
  rw [he, div_right_comm] at h
  unfold A p at h
  linarith only [h,hcst,le_abs_self B]


/-- Rates are measured in units of N. Use X = H × states, zero extension
of v and block diagonal rates for domains with a common reference measure. -/
theorem weighted_maximum_finite (μ v R B : X → ℝ) (c r : Kernel X)
    (Y : X → I → ℝ) (l δ V D b C : ℝ) (hl : 0 < l) (hd : 0 ≤ δ)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x*r x y = μ y*r y x)
    (hc : ∀ x y, r x y ≤ c x y)
    (hstep : ∀ x i y, 0 < c x y → |Y x i-Y y i| ≤ δ)
    (hv : ∀ x i, ∑ y, c x y * |Y x i-Y y i| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y-r x y) ≤ D)
    (hmax : ∀ x i, Y x i ≤ R x) (ha : ∀ x, ∃ i, Y x i = R x)
    (dr : ∀ x, v x ≠ 0 → ∀ i, b*R x-C*(R x-Y x i)-B x ≤ gen c (fun y => Y y i) x)
    (T : ℝ) (ht : T = ∑ x, μ x*v x^2) (hp : 0 < T) :
    b*((∑ x, μ x*v x^2*R x)/T) ≤ (∑ x, μ x*v x^2*|B x|)/T +
      ((∑ x, μ x*v x*gen r v x)/T)/l +
      max C 0 * (log (Fintype.card I)/l) + cost l δ V D := by
  let E := max C 0 * (log (Fintype.card I)/l) + cost l δ V D
  have h : ∀ x, b*(μ x*v x^2*R x) ≤ μ x*v x^2*|B x| +
      μ x*v x^2*(gen r (Z l Y) x/Z l Y x)/l + E*(μ x*v x^2) := by
    intro x
    by_cases hx : v x = 0
    · simp [hx]
    have a := pointwise c r Y x l δ V D b C (R x) (B x) hl hd (hr x) (hc x)
      (hstep x) (hv x) (hD x hx) (hmax x) (ha x) (dr x hx)
    unfold E
    linear_combination mul_le_mul_of_nonneg_left a (mul_nonneg (hm x) (sq_nonneg (v x)))
  have s := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, ← ht] at s
  have g := div_le_div_of_nonneg_right (ground μ v _ r hm hr rev (Zpos l Y)) hl.le
  have q := s.trans (add_le_add (add_le_add le_rfl g) le_rfl)
  unfold E at q
  apply le_of_mul_le_mul_left _ hp
  linear_combination (norm := (field_simp; ring_nf)) q

  exact le_rfl

/-- Uniform scalar consequence of the finite bound, with δ = α/n,
l = √n and normalized variation and deletion budgets. -/
theorem weighted_maximum_tendsto (R B : ℕ → ℝ) (M : ℕ → ℕ)
    (b K C α V D c s : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ (M n : ℝ) ≤ c*(n:ℝ)^s)
    (hB : Tendsto B atTop (nhds 0))
    (h : ∀ᶠ n in atTop, 0 ≤ R n ∧
      b * R n ≤ B n + K / √(n:ℝ) + C*(log (M n)/√(n:ℝ)) +
        cost (√(n:ℝ)) (α/(n:ℝ)) V D) :
    Tendsto R atTop (nhds 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi := ((tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hn).inv_tendsto_atTop
  simp only [Function.comp_def, ← sqrt_eq_rpow] at hi
  change Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (nhds 0) at hi
  have hl : Tendsto (fun n : ℕ => log (M n)/√(n:ℝ)) atTop (nhds 0) := by
    have hu := (hi.const_mul (log c)).add (log_over_sqrt_tendsto.const_mul s)
    rw [mul_zero,mul_zero,add_zero] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hM] with n hn'
      exact div_nonneg (log_nonneg (by exact_mod_cast hn'.1)) (sqrt_nonneg _)
    · filter_upwards [hM, hn.eventually (eventually_gt_atTop 0)] with n hm np
      have a := log_le_log (show (0:ℝ) < M n by exact_mod_cast hm.1) hm.2
      rw [log_mul hc.ne' (rpow_pos_of_pos np _).ne', log_rpow np] at a
      rw [← sqrt_eq_rpow]
      convert div_le_div_of_nonneg_right a (sqrt_nonneg (n:ℝ)) using 1
      ring
  have he : Tendsto (fun n : ℕ => cost (√(n:ℝ)) (α/(n:ℝ)) V D) atTop (nhds 0) := by
    have hd := (hn.inv_tendsto_atTop.const_mul α).mul_const D
    have ht := hi.const_mul α
    have hh := hd.add (((ht.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)).mul_const V).div_const 2)
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n np
    have eq : √(n:ℝ)*(α/(n:ℝ)) = α*(√(n:ℝ))⁻¹ := by
      have hp := sqrt_pos.mpr np
      field_simp
      linear_combination α * sq_sqrt np.le
    simp only [cost, Function.comp_apply, Pi.inv_apply]
    rw [← eq]
    ring
  have hh := (((hB.add (hi.const_mul K)).add (hl.const_mul C)).add he).div_const b
  simp only [mul_zero, add_zero, zero_div] at hh
  refine squeeze_zero' (h.mono fun _ a => a.1) ?_ hh
  filter_upwards [h] with n a
  rw [le_div_iff₀ hb, mul_comm, ← div_eq_mul_inv]
  exact a.2

end
end RHM.Drift
