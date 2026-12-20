import RHM.Parts.P19S2

/-! Explicit one-step bounds for the interior codegree recursion. -/
namespace RHM.Parts.P19S2.Windows
open Filter Real Drift
noncomputable section

/-- A finite upper bound usable prior to taking a limit. -/
def budget (n a : ℕ) (b K α V D E input : ℝ) :=
  (input + E / n + K / √(n:ℝ) + b * (log (n ^ a : ℕ) / √(n:ℝ)) +
    cost (√(n:ℝ)) (α/(n:ℝ)) V D) / b

theorem budget_le {n a : ℕ} {b K α V D E y input upper : ℝ} (hb : 0 < b)
    (hi : input ≤ upper)
    (est : b * y ≤ input + E / n + K / √(n:ℝ) +
      b * (log (n ^ a : ℕ) / √(n:ℝ)) + cost (√(n:ℝ)) (α/(n:ℝ)) V D) :
    y ≤ budget n a b K α V D E upper := by
  unfold budget
  rw [le_div_iff₀ hb,mul_comm]
  exact est.trans (by gcongr)

/-- The numerical upper bound itself vanishes, independently of any
choice of states, degrees, or admissible law. -/
theorem budget_zero (a : ℕ) (b K α V D E : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n => budget n a b K α V D E (u n)) atTop (nhds 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    by simpa only [Function.comp_def, sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp hn
  have small (c : ℝ) : Tendsto (fun n : ℕ => c / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hn
  have root (c : ℝ) : Tendsto (fun n : ℕ => c / √(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  have prod : Tendsto (fun n : ℕ => √(n:ℝ) * (α / n)) atTop (nhds 0) := by
    apply (root α).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hp
    have := sqrt_pos.mpr hp
    field_simp
    linear_combination -α * sq_sqrt hp.le
  have cost0 : Tendsto (fun n : ℕ => cost (√(n:ℝ)) (α/n) V D) atTop (nhds 0) := by
    have t := ((small α).mul_const D).add (((prod.mul prod.rexp).mul_const V).div_const 2)
    simp only [mul_zero,zero_mul,zero_div,add_zero] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    unfold cost
    ring
  have ent : Tendsto (fun n : ℕ => log (n^a : ℕ) / √(n:ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_pow,sqrt_eq_rpow] using log_power_over_sqrt_tendsto a
  simpa only [budget, mul_zero,add_zero,zero_div] using
    ((((hu.add (small E)).add (root K)).add (ent.const_mul b)).add cost0).div_const b

end
end RHM.Parts.P19S2.Windows
