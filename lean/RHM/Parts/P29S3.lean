import RHM.Residual
import RHM.Correlation.Weight

namespace RHM.Parts.P29S3
open Finset Filter Pairs Residual P19S1
open scoped Topology
noncomputable section

/-- The same off-diagonal maximum, expressed as an iSup or finite maximum. -/
theorem xi_eq (s : Parameters) (hs : Feasible s) (x : Pairs.X s) :
    Residual.xi s x = Patterns.xi s x := by
  have hn : 0 < s.n := by have := (sizes s hs).1; omega
  letI : Nonempty (Fin s.n) := ⟨⟨0,hn⟩⟩
  apply le_antisymm
  · unfold Residual.xi
    apply ciSup_le
    intro i
    apply ciSup_le
    intro j
    by_cases h : i = j
    · simpa [Residual.dev,h] using Patterns.xi_nonneg s x
    · simpa [Residual.dev,h] using Patterns.xi_le s x i j h
  · rw [Patterns.xi,dif_pos hn]
    apply sup'_le
    intro t _
    by_cases h : t.1 = t.2
    · simpa [h] using (Residual.bounds s hs x).2.2.1
    · simpa [h,Residual.dev] using Residual.dev_le s x t.1 t.2

/-- The residual law on the reduced family, with exactly N/r blocks. -/
def law (s : Parameters) (F : Pairs.X (reduced s) → ℝ) : ℝ :=
  Observables.law (seatPsi (reduced s) (k := s.N / s.r))
    (lift (reduced s) (s.N / s.r) F)

theorem law_admissible (s : Parameters) (hs : Feasible s) :
    Admissible (reduced s) (law s) 2 0 := by
  have h := reduced_weights s hs
  apply psi_admissible
  · exact h.1
  · simpa only [reduced_N] using h.2

theorem expectation_eq (s : Parameters) (hs : Feasible s) :
    expectation s = law s (Patterns.xi (reduced s)) := by
  have e : Residual.xi (reduced s) = Patterns.xi (reduced s) :=
    funext (xi_eq _ (reduced_feasible s hs))
  unfold expectation law lift
  rw [e]

theorem law_one (s : Parameters) (hs : Feasible s) : law s (fun _ => 1) = 1 := by
  have hm := (reduced_weights s hs).1
  simp only [law,lift,Observables.law,mul_one]
  exact div_self (ne_of_gt hm)

theorem expectation_bounds (s : Parameters) (hs : Feasible s) :
    0 ≤ expectation s ∧ expectation s ≤ 1 := by
  rw [expectation_eq s hs]
  refine ⟨LowerDegrees.Wpos _ (law_admissible s hs) (Patterns.xi_nonneg _), ?_⟩
  have h := Correlation.weighted_affine (reduced s) (law_admissible s hs)
    (Patterns.xi (reduced s)) (fun _ => 0) 0 1 (fun x => by
      rw [← xi_eq _ (reduced_feasible s hs) x]
      simpa using (Residual.bounds _ (reduced_feasible s hs) x).2.2.2)
  simpa using h

/-- Input from 20: only a sequence theorem for this admissible law is needed.
The parameter size may skip integers, as in a counterexample sequence. -/
def Sequential (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ P : ℕ → Parameters,
    (∀ i, (P i).r = r) → (∀ i, Feasible (P i)) →
    (∀ i, i ≤ (P i).n) → (∀ i, η ≤ (P i).p) →
    (∀ i, Admissible (reduced (P i)) (law (P i)) 2 0) →
    Tendsto (fun i => law (P i) (Patterns.xi (reduced (P i)))) atTop (𝓝 0)

/-- Sequential concentration implies a threshold uniform over feasible parameters. -/
theorem concentration {r : ℕ} (h : Sequential r) : Residual.Concentration r := by
  intro η hη ε hε
  by_contra hn
  push_neg at hn
  choose P hr hs hsize hp hbad using hn
  have lim := h η hη P hr hs hsize hp (fun i => law_admissible _ (hs i))
  have small := lim.eventually (ge_mem_nhds (show (0:ℝ) < ε/2 by positivity))
  obtain ⟨i,hi⟩ := small.exists
  have bad := hbad i
  rw [expectation_eq _ (hs i)] at bad
  linarith

/-- The remaining three-stage correlation input, before the weight conversion. -/
def PeakSequential (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ P : ℕ → Parameters,
    (∀ i, (P i).r = r) → (∀ i, Feasible (P i)) →
    (∀ i, i ≤ (P i).n) → (∀ i, η ≤ (P i).p) →
    (∀ i, Admissible (reduced (P i)) (law (P i)) 2 0) →
    Tendsto (fun i => law (P i) (Correlation.peakB (reduced (P i)))) atTop (𝓝 0)

/-- The finite estimates of 20 remove the collision remainder even along
sequences whose vertex counts skip integers. -/
theorem sequential_of_peak {r : ℕ} (h : PeakSequential r) : Sequential r := by
  intro η hη P hr hs hsize hp hw
  have grows : Tendsto (fun i => (P i).n) atTop atTop :=
    tendsto_atTop_mono hsize tendsto_id
  have tail : Tendsto (fun i => ((r-1).factorial:ℝ)/η/((P i).n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grows)
  apply Correlation.weight_zero (1/η) (h η hη P hr hs hsize hp hw) tail
  apply Filter.Eventually.of_forall
  intro i
  let s := P i
  have hf : Feasible (reduced s) := reduced_feasible s (hs i)
  have hn : 0 < (reduced s).n := by have := (sizes _ hf).1; omega
  have hq := (sizes _ hf).2
  have eq : (reduced s).q = s.q := by
    change min s.q (s.D-s.q) = s.q
    exact min_eq_left (by unfold Parameters.q; omega)
  have hd : (reduced s).d = (reduced s).q := eq.symm
  have ep : (reduced s).p = s.p := by unfold Parameters.p; rw [eq]; rfl
  have hp' : η ≤ (reduced s).p := by rw [ep]; exact hp i
  refine ⟨LowerDegrees.Wpos _ (hw i) (Patterns.xi_nonneg _), ?_⟩
  have b := Correlation.weighted_xi_le (reduced s) (hw i) hn hd hq hη hp'
  have c := Correlation.collision_ratio_le (reduced s) hf.uniformity hn hq hη hp'
  have e : (reduced s).r = r := hr i
  rw [e] at c b
  have t := b.trans (add_le_add_left c _)
  convert t using 1 <;> dsimp only [s, reduced] <;> ring

theorem concentration_of_peak {r : ℕ} (h : PeakSequential r) : Residual.Concentration r :=
  concentration (sequential_of_peak h)

/-- Direct handoff to the existing spectral-point theorem; no spectral proof is repeated. -/
theorem interior {r : ℕ} (h : Sequential r) (η : ℝ) (hη : 0 < η)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n → η ≤ s.p →
      Residual.result s τ :=
  Residual.interior (concentration h) η hη τ hτ

end
end RHM.Parts.P29S3
