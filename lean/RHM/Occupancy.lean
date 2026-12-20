import RHM.Parts.P23S1.Sparse

/-! Occupancy integration. Sparse results are exported by P23S1.Sparse.
Interior results below take the remaining pattern/trace estimates as inputs. -/
namespace RHM.Occupancy
open Finset MatrixBounds Filter
open scoped Matrix.L2OpNorm Topology
noncomputable section

 theorem normalized_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : IsSymm U) {N T : ℝ} (hN : 0 < N)
    (hT : traceFour U / N^4 ≤ T) : ‖U‖ / N ≤ √(√T) := by
  have hn : √(√(N^4)) = N := by
    rw [show N^4 = (N^2)^2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hN.le]
  have eq : √(√(traceFour U / N^4)) = √(√(traceFour U)) / N := by
    rw [Real.sqrt_div (traceFour_nonneg U hU), Real.sqrt_div (Real.sqrt_nonneg _), hn]
  calc ‖U‖ / N ≤ √(√(traceFour U)) / N :=
        div_le_div_of_nonneg_right (l2_opNorm_le_of_normBound U (by positivity)
          (normBound_traceFour U hU)) hN.le
    _ = √(√(traceFour U / N^4)) := eq.symm
    _ ≤ √(√T) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hT)

/-- A common trace envelope is taken over all roots separately in each state. -/
 theorem normalized_root_le {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    (G : ρ → Matrix ι ι ℝ) (hG : ∀ R, IsSymm (G R))
    {N T : ℝ} (hN : 0 < N) (hT : ∀ R, traceFour (G R) / N^4 ≤ T) :
    (⨆ R, ‖G R‖) / N ≤ √(√T) := by
  apply (div_le_iff₀ hN).mpr
  apply Real.iSup_le
  · intro R
    exact (div_le_iff₀ hN).mp (normalized_norm_le (G R) (hG R) hN (hT R))
  · positivity

/-- Probability-weighted finite interior estimate; the root supremum stays
inside the state sum. TF and TG may depend on the state. -/
 theorem weighted_interior {α ι ρ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (w TF TG : α → ℝ) (F : α → Matrix ι ι ℝ) (G : α → ρ → Matrix ι ι ℝ)
    {N : ℝ} (hN : 0 < N) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hf : ∀ x, IsSymm (F x)) (hg : ∀ x R, IsSymm (G x R))
    (hTF : ∀ x, 0 ≤ TF x) (hTG : ∀ x, 0 ≤ TG x)
    (bf : ∀ x, traceFour (F x) / N^4 ≤ TF x)
    (bg : ∀ x R, traceFour (G x R) / N^4 ≤ TG x) :
    (∑ x, w x * (‖F x‖ / N + (⨆ R, ‖G x R‖) / N)) ≤
      √(√(∑ x, w x * TF x)) + √(√(∑ x, w x * TG x)) := by
  calc _ ≤ ∑ x, w x * (√(√(TF x)) + √(√(TG x))) := by
          apply sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left
            (add_le_add (normalized_norm_le _ (hf x) hN (bf x))
              (normalized_root_le _ (hg x) hN (bg x))) (hw x)
    _ = (∑ x, w x * √(√(TF x))) + ∑ x, w x * √(√(TG x)) := by
          simp_rw [mul_add, sum_add_distrib]
    _ ≤ _ := add_le_add
      (weighted_fourth_root_le univ w TF (fun x _ => hw x) hw1 (fun x _ => hTF x))
      (weighted_fourth_root_le univ w TG (fun x _ => hw x) hw1 (fun x _ => hTG x))

/-- Application to the occupancy matrices. The trace hypotheses are the
interface supplied by ticket 23-3; root bounds are uniform within each state. -/
 theorem occupancy_weighted {α V ι : Type*} [Fintype α] [Fintype V]
    [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (E : α → Finset (Finset V)) (β : α → ι → V) (Q : α → ι → Finset V)
    (roots : Type*) (root : roots → Finset V) (w TF TG : α → ℝ) (p : ℝ)
    {N : ℝ} (hN : 0 < N) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hTF : ∀ x, 0 ≤ TF x) (hTG : ∀ x, 0 ≤ TG x)
    (bf : ∀ x, traceFour (Parts.P23S1.Fmat (E x) p (β x) (Q x)) / N^4 ≤ TF x)
    (bg : ∀ x R, traceFour (Parts.P23S1.Gmat (E x) p (β x) (root R)) / N^4 ≤ TG x) :
    (∑ x, w x * (‖Parts.P23S1.Fmat (E x) p (β x) (Q x)‖ / N +
      (⨆ R, ‖Parts.P23S1.Gmat (E x) p (β x) (root R)‖) / N)) ≤
      √(√(∑ x, w x * TF x)) + √(√(∑ x, w x * TG x)) := by
  apply weighted_interior w TF TG _ _ hN hw hw1
    (fun x => Parts.P23S1.Fmat_symm p)
    (fun x R => Parts.P23S1.Gmat_symm p (root R)) hTF hTG bf bg

/-- Converts the two averaged trace estimates to the required vanishing norm. -/
 theorem interior_tendsto {Φ EF EG : ℕ → ℝ}
    (h0 : ∀ᶠ n in atTop, 0 ≤ Φ n)
    (hb : ∀ᶠ n in atTop, Φ n ≤ √(√(EF n)) + √(√(EG n)))
    (hf : Tendsto EF atTop (nhds 0)) (hg : Tendsto EG atTop (nhds 0)) :
    Tendsto Φ atTop (nhds 0) := by
  apply squeeze_zero' h0 hb
  simpa using hf.sqrt.sqrt.add hg.sqrt.sqrt

/-- Removing the inverse density factor on an interior regime. -/
 theorem interior_density_bound {p η E C n : ℝ}
    (hη : 0 < η) (hp : η ≤ p) (hE : 0 ≤ E) (hC : 0 ≤ C) (hn : 0 < n) :
    (p^4)⁻¹ * E + C / (n*p^4) ≤ (η^4)⁻¹ * E + C / (n*η^4) := by
  have hpow : η^4 ≤ p^4 := pow_le_pow_left₀ hη.le hp 4
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by simpa only [one_div] using (one_div_le_one_div_of_le (by positivity) hpow)) hE)
    (div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_left hpow hn.le))

-- Sparse actual-seat theorem, with its original regime and J hypotheses.
export RHM.Parts.P23S1 (sparse_star star_bounds)

 theorem interior_cost_tendsto (p E : ℕ → ℝ) {η C : ℝ}
    (hη : 0 < η) (hC : 0 ≤ C)
    (hp : ∀ᶠ n in atTop, η ≤ p n) (hE : ∀ᶠ n in atTop, 0 ≤ E n)
    (he : Tendsto E atTop (nhds 0)) :
    Tendsto (fun n => ((p n)^4)⁻¹ * E n + C / ((n:ℝ)*(p n)^4))
      atTop (nhds 0) := by
  have lim : Tendsto (fun n => (η^4)⁻¹ * E n +
      (C / η^4) * (n:ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (he.const_mul ((η^4)⁻¹)).add
      (tendsto_inverse_atTop_nhds_zero_nat.const_mul (C / η^4))
  apply squeeze_zero' _ _ lim
  · filter_upwards [hE] with n hn
    positivity
  · filter_upwards [hp,hE,eventually_gt_atTop 0] with n hp he hn
    have b := interior_density_bound hη hp he hC (by exact_mod_cast hn : (0:ℝ) < n)
    convert b using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Interior vanishing from the two averaged trace envelopes. Constants absorb
256/16 and the fixed-r collision counts in the output of 23-3. -/
 theorem interior_from_errors (Φ p EF EG : ℕ → ℝ) {η CF CG : ℝ}
    (hη : 0 < η) (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hp : ∀ᶠ n in atTop, η ≤ p n)
    (hEF : ∀ᶠ n in atTop, 0 ≤ EF n) (hEG : ∀ᶠ n in atTop, 0 ≤ EG n)
    (hf : Tendsto EF atTop (nhds 0)) (hg : Tendsto EG atTop (nhds 0))
    (h0 : ∀ᶠ n in atTop, 0 ≤ Φ n)
    (hb : ∀ᶠ n in atTop, Φ n ≤
      √(√(((p n)^4)⁻¹ * EF n + CF / ((n:ℝ)*(p n)^4))) +
      √(√(((p n)^4)⁻¹ * EG n + CG / ((n:ℝ)*(p n)^4)))) :
    Tendsto Φ atTop (nhds 0) :=
  interior_tendsto h0 hb
    (interior_cost_tendsto p EF hη hCF hp hEF hf)
    (interior_cost_tendsto p EG hη hCG hp hEG hg)

end
end RHM.Occupancy
