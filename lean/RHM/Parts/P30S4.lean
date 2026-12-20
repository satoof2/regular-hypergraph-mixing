import RHM.Squares
import RHM.Residual
namespace RHM.Parts.P30S4
open Pairs Spectrum Seats P12S1 Finset
noncomputable section
variable (s : Parameters) {k : ℕ}

lemma energy (hs : Feasible s) (hk : k*s.r = s.n*s.d) (f : X s → ℝ) :
    inner (L (k := k) f) (L (k := k) f) =
      inner (laplacian s.A (paperKernel s) f) (laplacian s.A (paperKernel s) f) := by
  obtain ⟨x,_,_⟩ := hs.two_states
  unfold inner
  simp_rw [L_eq_laplacian s (s.A_pos hs x)]
  exact mean_family (by have := hs.uniformity; omega) hk
    (fun y => laplacian s.A (paperKernel s) f y * laplacian s.A (paperKernel s) f y)

lemma nonneg (f : X s → ℝ) : 0 ≤ S (k := k) f := by
  unfold S mean
  positivity

theorem positive (hs : Feasible s) (hk : k*s.r = s.n*s.d) (f : X s → ℝ)
    (h : ∃ x y, f x ≠ f y) : 0 < S (k := k) f := by
  obtain ⟨x,y,ne⟩ := h
  letI : Nonempty (X s) := ⟨x⟩
  by_contra! l
  have z := le_antisymm l (nonneg s f)
  have e := energy s hs hk f
  have ez : L (k := k) f = 0 := funext fun a => Squares.L_zero a f z
  rw [ez] at e
  have h0 : inner (laplacian s.A (paperKernel s) f) (laplacian s.A (paperKernel s) f) = 0 :=
    e.symm.trans (by simp [inner,mean])
  rw [inner_eq_dot] at h0
  have hl : laplacian s.A (paperKernel s) f = 0 := by
    by_contra hn
    exact (div_pos (dot_self_pos hn) (by positivity : (0:ℝ) < Fintype.card (X s))).ne' h0
  apply ne
  apply (fixed_iff_const (paperKernel_isMarkov s hs) (paperKernel_reversible s)
    (connected s hs) f).mp _ x y
  funext a
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hl a)).resolve_left (s.A_pos hs x).ne')).symm

def Lower (k : ℕ) (c : ℝ) := ∀ f : X s → ℝ, 0 < S (k := k) f →
  c * s.N * S (k := k) f ≤ 2 * inner (L (k := k) f) (L (k := k) f)

theorem moment (hs : Feasible s) (hk : k*s.r = s.n*s.d) {c : ℝ} (h : Lower s k c)
    (f : X s → ℝ) :
    c * inner f (scaledLaplacian s.A s.N (paperKernel s) f) ≤
      inner (scaledLaplacian s.A s.N (paperKernel s) f) (scaledLaplacian s.A s.N (paperKernel s) f) := by
  obtain ⟨x,_,_⟩ := hs.two_states
  have hn := N_pos s hs
  have a : c * s.N * S (k := k) f ≤ 2 * inner (L (k := k) f) (L (k := k) f) := by
    rcases (nonneg s (k := k) f).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact mul_nonneg (by norm_num) (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity))
    exact h f e
  rw [energy s hs hk,S_eq_two_inner_laplacian s (by have := hs.uniformity; omega) hk
    (s.A_pos hs x)] at a
  let g := laplacian s.A (paperKernel s) f
  have e : inner f (scaledLaplacian s.A s.N (paperKernel s) f) = inner f g / s.N := by
    simp only [inner,mean,scaledLaplacian,g,← mul_div_assoc,← sum_div]
    rw [div_right_comm]
  have d : inner (scaledLaplacian s.A s.N (paperKernel s) f)
      (scaledLaplacian s.A s.N (paperKernel s) f) = inner g g / (s.N*s.N : ℝ) := by
    simp only [inner,mean,scaledLaplacian,g,div_mul_div_comm,← sum_div]
    rw [div_right_comm]
  rw [e,d,← mul_div_assoc,← div_div]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [le_div_iff₀ hn]
  unfold g
  linarith

theorem lower_gap (hs : Feasible s) (hk : k*s.r = s.n*s.d) {c : ℝ} (h : Lower s k c) :
    c ≤ s.A / s.N * gap (paperKernel s) := by
  obtain ⟨x,y,ne⟩ := hs.two_states
  letI : Nontrivial (X s) := ⟨x,y,ne⟩
  exact second_moment_gap (paperKernel_isMarkov s hs) (paperKernel_reversible s)
    (connected s hs) (div_pos (s.A_pos hs x) (N_pos s hs)) (fun f _ => moment s hs hk h f)

end
end RHM.Parts.P30S4
