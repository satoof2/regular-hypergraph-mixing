import RHM.Occupancy
namespace RHM.Parts.P23S6
open Finset Filter P12S1 P19S1 P23S1 Seats
open scoped Matrix.L2OpNorm Topology
noncomputable section
variable {s : Parameters} {k : ℕ} (f : X s → ℝ)
def weight (z : ArrS s k) : ℝ :=
  ((∑ t, gradient f t z ^ 2) / Fintype.card (ArrS s k)) / S (k := k) f
lemma weight_nonneg (hs : 0 < S (k := k) f) (z : ArrS s k) :
    0 ≤ weight f z := by
  unfold weight
  positivity
lemma weighted_eq (hs : 0 < S (k := k) f) (U : ArrS s k → ℝ) :
    (∑ z, weight f z * U z) = starAvg f hs U := by
  unfold weight starAvg E_star mean
  simp only [← sum_mul, sum_div]
  apply sum_congr rfl
  intro z _
  rw [← sum_div, ← sum_div]
  ring
lemma weight_sum (hs : 0 < S (k := k) f) :
    ∑ z : ArrS s k, weight f z = 1 := by
  have h := weighted_eq f hs (fun _ => 1)
  simp only [starAvg, E_star, mul_one] at h
  change (∑ z, weight f z) = S (k := k) f / S (k := k) f at h
  simpa only [div_self hs.ne'] using h
lemma state_average (hs : 0 < S (k := k) f) (U : X s → ℝ) :
    (∑ z : ArrS s k, weight f z * U (family z.val z.property)) =
      starAvg f hs (P19S1.lift s k U) := weighted_eq f hs _
/-- The marginal law is the admissible state law used by ticket 19. -/
theorem weight_admissible (h : Regime s) (hs : 0 < S (k := k) f)
    (hj : J s.N f (N_pos s h) hs ≤ 4*(s.r:ℝ)+4) :
    Admissible s (fun U => ∑ z : ArrS s k, weight f z * U (family z.val z.property))
      (4*s.r+4) (4*s.r) := by
  have eq : (fun U => ∑ z : ArrS s k, weight f z * U (family z.val z.property)) =
      (fun U => E_star f hs (fun z _ => lift s k U z)) := by
    funext U
    exact state_average f hs U
  rw [eq]
  exact star_admissible s h f hs hj

theorem occupancy_star (hs : 0 < S (k := k) f)
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (E : ArrS s k → Finset (Finset V)) (β : ArrS s k → ι → V)
    (Q : ArrS s k → ι → Finset V) (roots : Type*) (root : roots → Finset V)
    (TF TG : ArrS s k → ℝ) (p : ℝ) {N : ℝ} (hN : 0 < N)
    (hTF : ∀ z, 0 ≤ TF z) (hTG : ∀ z, 0 ≤ TG z)
    (bf : ∀ z, MatrixBounds.traceFour (Fmat (E z) p (β z) (Q z)) / N^4 ≤ TF z)
    (bg : ∀ z R, MatrixBounds.traceFour (Gmat (E z) p (β z) (root R)) / N^4 ≤ TG z) :
    starAvg f hs (fun z => ‖Fmat (E z) p (β z) (Q z)‖ / N +
      (⨆ R, ‖Gmat (E z) p (β z) (root R)‖) / N) ≤
    √(√(starAvg f hs TF)) + √(√(starAvg f hs TG)) := by
  simpa only [weighted_eq f hs] using
    Occupancy.occupancy_weighted E β Q roots root (weight f) TF TG p hN
      (weight_nonneg f hs) (weight_sum f hs) hTF hTG bf bg
/-- Vertex counts may differ from the sequence index. -/
theorem cost_tendsto (n : ℕ → ℕ) (p E : ℕ → ℝ) {η C : ℝ}
    (hn : Tendsto n atTop atTop) (hη : 0 < η) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in atTop, η ≤ p i) (hE : ∀ᶠ i in atTop, 0 ≤ E i)
    (he : Tendsto E atTop (nhds 0)) :
    Tendsto (fun i => ((p i)^4)⁻¹ * E i + C / ((n i:ℝ)*(p i)^4))
      atTop (nhds 0) := by
  have lim : Tendsto (fun i => (η^4)⁻¹ * E i +
      (C / η^4) * (n i:ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (he.const_mul ((η^4)⁻¹)).add
      ((tendsto_inverse_atTop_nhds_zero_nat.comp hn).const_mul (C / η^4))
  apply squeeze_zero' _ _ lim
  · filter_upwards [hE] with i hi
    positivity
  · filter_upwards [hp,hE,hn.eventually (eventually_gt_atTop 0)] with i hp he hi
    have b := Occupancy.interior_density_bound hη hp he hC
      (by exact_mod_cast hi : (0:ℝ) < n i)
    convert b using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Both nonnegative summands vanish; the root maximum remains inside G. -/
theorem separate_limits (F G EF EG : ℕ → ℝ)
    (hf0 : ∀ᶠ i in atTop, 0 ≤ F i) (hg0 : ∀ᶠ i in atTop, 0 ≤ G i)
    (hb : ∀ᶠ i in atTop, F i + G i ≤ √(√(EF i)) + √(√(EG i)))
    (hf : Tendsto EF atTop (nhds 0)) (hg : Tendsto EG atTop (nhds 0)) :
    Tendsto (fun i => F i + G i) atTop (nhds 0) ∧
    Tendsto F atTop (nhds 0) ∧ Tendsto G atTop (nhds 0) := by
  have h := Occupancy.interior_tendsto
    (hf0.and hg0 |>.mono fun _ h => add_nonneg h.1 h.2) hb hf hg
  refine ⟨h, squeeze_zero' hf0 ?_ h, squeeze_zero' hg0 ?_ h⟩
  · filter_upwards [hg0] with i hi
    linarith
  · filter_upwards [hf0] with i hi
    linarith

theorem seat_bound (hs : 0 < S (k := k) f) (hN : (0:ℝ) < s.N)
    (TF TG : ArrS s k → ℝ) (hTF : ∀ z, 0 ≤ TF z) (hTG : ∀ z, 0 ≤ TG z)
    (bf : ∀ z, MatrixBounds.traceFour (seatF s z) / (s.N:ℝ)^4 ≤ TF z)
    (bg : ∀ z (R : {R : Finset (Fin s.n) // R.card + 1 = s.r-1}),
      MatrixBounds.traceFour (seatG s z R.val) / (s.N:ℝ)^4 ≤ TG z) :
    starAvg f hs (fun z => phi s z + gamma s z) ≤
      √(√(starAvg f hs TF)) + √(√(starAvg f hs TG)) :=
  occupancy_star f hs (fun z => stateEdges (family z.val z.property))
    label residual _ Subtype.val TF TG s.p hN hTF hTG bf bg

/-- Conditional interior theorem for arbitrary function and parameter sequences.
The two averaged trace envelopes are supplied by the pattern estimates. -/
theorem interior_star (P : ℕ → Parameters) (blocks : ℕ → ℕ)
    (fn : ∀ i, X (P i) → ℝ)
    (hs : ∀ i, 0 < S (k := blocks i) (fn i))
    (hN : ∀ i, (0:ℝ) < (P i).N)
    (TF TG : ∀ i, ArrS (P i) (blocks i) → ℝ)
    (hTF : ∀ i z, 0 ≤ TF i z) (hTG : ∀ i z, 0 ≤ TG i z)
    (bf : ∀ i z, MatrixBounds.traceFour (seatF (P i) z) / ((P i).N:ℝ)^4 ≤ TF i z)
    (bg : ∀ i z (R : {R : Finset (Fin (P i).n) // R.card + 1 = (P i).r-1}),
      MatrixBounds.traceFour (seatG (P i) z R.val) / ((P i).N:ℝ)^4 ≤ TG i z)
    (hf : Tendsto (fun i => starAvg (fn i) (hs i) (TF i)) atTop (nhds 0))
    (hg : Tendsto (fun i => starAvg (fn i) (hs i) (TG i)) atTop (nhds 0)) :
    Tendsto (fun i => starAvg (fn i) (hs i) (fun z => phi (P i) z + gamma (P i) z)) atTop (nhds 0) ∧
    Tendsto (fun i => starAvg (fn i) (hs i) (phi (P i))) atTop (nhds 0) ∧
    Tendsto (fun i => starAvg (fn i) (hs i) (gamma (P i))) atTop (nhds 0) := by
  have add (i) : starAvg (fn i) (hs i) (fun z => phi (P i) z + gamma (P i) z) =
      starAvg (fn i) (hs i) (phi (P i)) + starAvg (fn i) (hs i) (gamma (P i)) := by
    simp only [← weighted_eq, mul_add, sum_add_distrib]
  simp_rw [add]
  apply separate_limits
  · exact Filter.Eventually.of_forall fun i => starAvg_nonneg (hs i)
      (fun z => div_nonneg (norm_nonneg _) (hN i).le)
  · exact Filter.Eventually.of_forall fun i => starAvg_nonneg (hs i)
      (fun z => div_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (hN i).le)
  · exact Filter.Eventually.of_forall fun i => by
      rw [← add]
      exact seat_bound (fn i) (hs i) (hN i) (TF i) (TG i) (hTF i) (hTG i) (bf i) (bg i)
  · exact hf
  · exact hg

/-- Averaging an affine envelope uses probability normalization. -/
lemma average_affine (hs : 0 < S (k := k) f) (U : ArrS s k → ℝ) (a b : ℝ) :
    starAvg f hs (fun z => a * U z + b) = a * starAvg f hs U + b := by
  simp only [← weighted_eq, mul_add, sum_add_distrib]
  simp_rw [show ∀ z : ArrS s k, weight f z * (a * U z) = a * (weight f z * U z) by
    intro z; ring]
  rw [← mul_sum, ← sum_mul, weight_sum f hs, one_mul]

/-- The 23-5 envelopes use a=256 or a=16 and the corresponding collision count C. -/
theorem average_cost_tendsto (P : ℕ → Parameters) (blocks : ℕ → ℕ)
    (fn : ∀ i, X (P i) → ℝ) (hs : ∀ i, 0 < S (k := blocks i) (fn i))
    (U : ∀ i, ArrS (P i) (blocks i) → ℝ) {η a C : ℝ}
    (hn : Tendsto (fun i => (P i).n) atTop atTop)
    (hη : 0 < η) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in atTop, η ≤ (P i).p) (hU : ∀ i z, 0 ≤ U i z)
    (hu : Tendsto (fun i => starAvg (fn i) (hs i) (U i)) atTop (nhds 0)) :
    Tendsto (fun i => starAvg (fn i) (hs i) (fun z =>
      (((P i).p)^4)⁻¹ * (a * U i z) + C / ((P i).n * ((P i).p)^4)))
      atTop (nhds 0) := by
  have eq (i) : starAvg (fn i) (hs i) (fun z =>
      (((P i).p)^4)⁻¹ * (a * U i z) + C / ((P i).n * ((P i).p)^4)) =
      (((P i).p)^4)⁻¹ * (a * starAvg (fn i) (hs i) (U i)) +
        C / ((P i).n * ((P i).p)^4) := by
    simp_rw [← mul_assoc]
    rw [average_affine]
  simp_rw [eq]
  apply cost_tendsto _ _ _ hn hη hC hp
  · exact Filter.Eventually.of_forall fun i => mul_nonneg ha (starAvg_nonneg (hs i) (hU i))
  · simpa using hu.const_mul a

/-- Application of the 256/16 deviation envelopes, with fixed collision constants. -/
theorem interior_costs (P : ℕ → Parameters) (blocks : ℕ → ℕ)
    (fn : ∀ i, X (P i) → ℝ) (hs : ∀ i, 0 < S (k := blocks i) (fn i))
    (hN : ∀ i, (0:ℝ) < (P i).N)
    (ε δ : ∀ i, ArrS (P i) (blocks i) → ℝ) {η CF CG : ℝ}
    (hn : Tendsto (fun i => (P i).n) atTop atTop)
    (hη : 0 < η) (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hp : ∀ᶠ i in atTop, η ≤ (P i).p)
    (hε : ∀ i z, 0 ≤ ε i z) (hδ : ∀ i z, 0 ≤ δ i z)
    (he : Tendsto (fun i => starAvg (fn i) (hs i) (ε i)) atTop (nhds 0))
    (hd : Tendsto (fun i => starAvg (fn i) (hs i) (δ i)) atTop (nhds 0))
    (bf : ∀ i z, MatrixBounds.traceFour (seatF (P i) z) / ((P i).N:ℝ)^4 ≤
      (((P i).p)^4)⁻¹ * (256 * ε i z) + CF / ((P i).n * ((P i).p)^4))
    (bg : ∀ i z (R : {R : Finset (Fin (P i).n) // R.card + 1 = (P i).r-1}),
      MatrixBounds.traceFour (seatG (P i) z R.val) / ((P i).N:ℝ)^4 ≤
      (((P i).p)^4)⁻¹ * (16 * δ i z) + CG / ((P i).n * ((P i).p)^4)) :
    Tendsto (fun i => starAvg (fn i) (hs i) (fun z => phi (P i) z + gamma (P i) z)) atTop (nhds 0) ∧
    Tendsto (fun i => starAvg (fn i) (hs i) (phi (P i))) atTop (nhds 0) ∧
    Tendsto (fun i => starAvg (fn i) (hs i) (gamma (P i))) atTop (nhds 0) := by
  apply interior_star P blocks fn hs hN
    (fun i z => (((P i).p)^4)⁻¹ * (256 * ε i z) + CF / ((P i).n * ((P i).p)^4))
    (fun i z => (((P i).p)^4)⁻¹ * (16 * δ i z) + CG / ((P i).n * ((P i).p)^4))
  · intro i z
    have := hε i z
    positivity
  · intro i z
    have := hδ i z
    positivity
  · exact bf
  · exact bg
  · exact average_cost_tendsto P blocks fn hs ε hn hη (by norm_num) hCF hp hε he
  · exact average_cost_tendsto P blocks fn hs δ hn hη (by norm_num) hCG hp hδ hd

end
end RHM.Parts.P23S6
