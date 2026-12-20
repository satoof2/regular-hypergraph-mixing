import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# RHM-15-2: polynomially many observables

If `1 ≤ M n ≤ n ^ c` eventually, then `log (M n) / √n → 0`.
This is the step `C₊ log M / λ → 0` of the weighted maximum lemma
(`main.tex`, Lemma `drift`) with `λ ≍ √n`.
-/

open Filter Real Topology

namespace RHM.Parts.P15S2

/-- `log x / √x → 0` as `x → ∞` over the reals. -/
theorem log_div_sqrt_tendsto_zero :
    Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards with x
  rw [sqrt_eq_rpow]

/-- `log n / √n → 0` along the natural numbers. -/
theorem log_div_sqrt_nat_tendsto_zero :
    Tendsto (fun n : ℕ => log n / √(n : ℝ)) atTop (𝓝 0) :=
  log_div_sqrt_tendsto_zero.comp tendsto_natCast_atTop_atTop

/-- Main statement: if `1 ≤ M n ≤ n ^ c` for all large `n` (any real `c`),
then `log (M n) / √n → 0`. -/
theorem log_div_sqrt_tendsto_zero_of_le_rpow (M : ℕ → ℝ) (c : ℝ)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ (n : ℝ) ^ c) :
    Tendsto (fun n : ℕ => log (M n) / √(n : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => c * (log n / √(n : ℝ))) atTop (𝓝 0) := by
    simpa using log_div_sqrt_nat_tendsto_zero.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hM] with n hn
    exact div_nonneg (log_nonneg hn.1) (sqrt_nonneg _)
  · filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog : log (M n) ≤ c * log n := by
      rw [← log_rpow hpos]
      exact log_le_log (by linarith [hn.1]) hn.2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (sqrt_nonneg _)

/-- Variant with a natural exponent `M n ≤ n ^ k`. -/
theorem log_div_sqrt_tendsto_zero_of_le_pow (M : ℕ → ℝ) (k : ℕ)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ M n ≤ (n : ℝ) ^ k) :
    Tendsto (fun n : ℕ => log (M n) / √(n : ℝ)) atTop (𝓝 0) :=
  log_div_sqrt_tendsto_zero_of_le_rpow M k (hM.mono fun n hn => ⟨hn.1, by
    rw [rpow_natCast]; exact hn.2⟩)

end RHM.Parts.P15S2
