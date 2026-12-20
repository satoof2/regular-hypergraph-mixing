import RHM.Residual.Mean
namespace RHM.Residual
open Finset Pairs Spectrum
noncomputable section
variable (s : Parameters)
lemma clock (hs : Feasible s) :
    ∃ E : X s ≃ X (reduced s), ∀ f : X (reduced s) → ℝ,
      scaledLaplacian s.A s.N (paperKernel s) (f ∘ E) =
        scaledLaplacian (reduced s).A s.N (paperKernel (reduced s)) f ∘ E := by
  unfold reduced
  rcases min_choice s.d (s.D-s.d) with h|h
  · rw [show s.q = s.d from h]
    exact ⟨Equiv.refl _,fun _ => rfl⟩
  · rw [show s.q = s.D-s.d from h]
    refine ⟨complementEquiv (by have := hs.uniformity; omega) hs.degree_bound,fun f => ?_⟩
    funext x
    exact congrArg (fun a : ℝ => a / s.N) (complement_laplacian s hs f x)

lemma same_target : target (reduced s) = target s := by
  have e : (reduced s).q = s.q := by
    change min s.q (s.D-s.q) = s.q
    exact min_eq_left (by unfold Parameters.q; omega)
  unfold target Parameters.p
  rw [e]
  rfl

lemma avg_comp {α β : Type} [Fintype α] [Fintype β] (E : α ≃ β) (f : β → ℝ) :
    mean (f ∘ E) = mean f := by
  unfold mean
  rw [Fintype.card_congr E]
  exact congrArg (fun a : ℝ => a / Fintype.card β) (Equiv.sum_comp E f)

def result (δ : ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ s.A / s.N * gap (paperKernel s) ≤ θ ∧
    (∃ g : X s → ℝ, mean g = 0 ∧ g ≠ 0 ∧
      scaledLaplacian s.A s.N (paperKernel s) g = θ • g) ∧
    |θ - target s| ≤ δ ∧ s.A / s.N * gap (paperKernel s) ≤ target s + δ

theorem spectral (hs : Feasible s) :
    result s (Real.sqrt (ratio (reduced s))) := by
  obtain ⟨x,y,h⟩ := hs.two_states
  letI : Nontrivial (X s) := ⟨x,y,h⟩
  obtain ⟨E,hE⟩ := clock s hs
  let t := reduced s
  have hf := reduced_feasible s hs
  let F := fun p => psi t p ∘ E
  have hc (p) : mean (F p) = 0 := (avg_comp E _).trans (centered t hf p)
  have hI (g : X t → ℝ) : inner (g ∘ E) (g ∘ E) = inner g g :=
    avg_comp E (fun z => g z * g z)
  have hm : (∑ p, inner (F p) (F p)) = H₀ t :=
    sum_congr rfl fun p _ => hI _
  have he (p) : scaledLaplacian s.A s.N (paperKernel s) (F p) - target s • F p =
      err t p ∘ E := by
    unfold F err t
    rw [hE,reduced_N,same_target]
    rfl
  have l := gap_le_of_residual (paperKernel_isMarkov s hs) (paperKernel_reversible s)
    (connected s hs) (div_pos (s.A_pos hs x) (N_pos s hs)) F hc
    (hm.symm ▸ mass_pos t hf) (target s)
  simp only [hm,he,hI] at l
  exact l

end
end RHM.Residual
