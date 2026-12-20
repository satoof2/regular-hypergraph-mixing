import RHM.Parts.P20S11

/-! Independent statement checks for Theorem 1 of the regular chain. -/
namespace RHM.Audit
open Parts P30S3

/-- The extra degree field in Feasible follows by counting incident edges. -/
theorem feasible (s : Parameters) (hr : 2 ≤ s.r) (hn : 0 < s.n)
    (h : Nontrivial (State s.n s.r s.d)) : Feasible s := by
  obtain ⟨x,y,ne⟩ := h.exists_pair_ne
  refine ⟨hr,?_,x,y,ne⟩
  let v : Fin s.n := ⟨0,hn⟩
  calc
    s.d = (x.val.filter (fun e => v ∈ e.val)).card := (x.property v).symm
    _ ≤ ((Finset.univ : Finset (Edge s.n s.r)).filter (fun e => v ∈ e.val)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = s.D := edge_degree_univ v (by omega)

theorem spectral_gap (s : Parameters) (hs : Feasible s)
    [Nontrivial (State s.n s.r s.d)] :
    gap (paperKernel s) = 1 - Spectrum.lambdaTwo (paperKernel_reversible s) :=
  Spectrum.gap_eq_one_sub_lambdaTwo (paperKernel_isMarkov s hs) (paperKernel_reversible s)

theorem mixing_minimum (s : Parameters) (hs : Feasible s) (ε : ℝ) (he : 0 < ε) :
    IsLeast {t : ℕ | ∀ x, tv (Spectrum.kernelPow (paperKernel s) t x) uniform ≤ ε} (mixTime s ε) :=
  ⟨attained s hs he, fun t ht => minimal s ε t ht⟩

variable {r : ℕ} (hr : 2 ≤ r)
include hr

/-- The common threshold precedes the degree and the mixing accuracy. -/
theorem theorem1 (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Nontrivial (State s.n s.r s.d) → m ≤ s.n →
      ((1-s.p)^3-τ ≤ s.A / s.N * gap (paperKernel s) ∧
        s.A / s.N * gap (paperKernel s) ≤ 2*(1-s.p)+τ) ∧
      (δ ≤ (s.q : ℝ)/s.D → ∃ θ : ℝ, 0 < θ ∧ G s ≤ θ ∧
        (∃ g : State s.n s.r s.d → ℝ, mean g = 0 ∧ g ≠ 0 ∧
          scaledLaplacian s.A s.N (paperKernel s) g = θ • g) ∧
        |θ - 2*(1-s.p)| ≤ τ ∧ G s ≤ 2*(1-s.p)+τ) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → (mixTime s ε : ℝ) ≤
        17 * (s.A / s.N) * (s.k * Real.log (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k) +
          Real.log (1/ε))) ∧
      (1/16:ℝ) * (s.q / ((s.n:ℝ)*s.d^2)) ≤ gap (paperKernel s) ∧
      gap (paperKernel s) ≤ 4 * (s.q / ((s.n:ℝ)*s.d^2)) := by
  obtain ⟨m,h⟩ := P20S11.theorem1 hr τ δ hτ hδ
  refine ⟨max 1 m,?_⟩
  intro s er nt hn
  exact h s er (feasible s (by omega) (by omega) nt) (by omega)

theorem uniform_gap (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Nontrivial (State s.n s.r s.d) → m ≤ s.n →
      (1-s.p)^3-τ ≤ G s ∧ G s ≤ 2*(1-s.p)+τ := by
  obtain ⟨m,h⟩ := theorem1 hr τ 1 hτ one_pos
  exact ⟨m,fun s er nt hn => (h s er nt hn).1⟩

theorem interior_spectrum (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Nontrivial (State s.n s.r s.d) → m ≤ s.n →
      δ ≤ (s.q : ℝ)/s.D → Residual.result s τ := by
  obtain ⟨m,h⟩ := theorem1 hr τ δ hτ hδ
  exact ⟨m,fun s er nt hn => (h s er nt hn).2.1⟩

theorem mixing_and_order :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Nontrivial (State s.n s.r s.d) → m ≤ s.n →
      Mixing s ∧ Main.OrderBound s := by
  obtain ⟨m,h⟩ := theorem1 hr 1 1 one_pos one_pos
  exact ⟨m,fun s er nt hn => (h s er nt hn).2.2⟩

end RHM.Audit
