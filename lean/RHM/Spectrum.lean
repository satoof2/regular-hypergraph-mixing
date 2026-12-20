import RHM.Spectrum.Eigen
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-! Finite spectral facts for a symmetric Markov kernel with the uniform measure:
the Rayleigh `gap` equals `1 - λ₂` and the least eigenvalue of `I - P` on mean-zero
functions; a second-moment bound and a residual bound locate eigenvalues; for lazy
kernels the total variation distance from every start is at most
`√|Ω| exp(-t gap) / 2`. -/
namespace RHM.Spectrum
open Matrix Finset

noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Kernel Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem isHermitian_of (hS : IsReversibleUniform P) : (Matrix.of P).IsHermitian := by
  ext i j; simp [hS]; exact hS j i

/-- The orthonormal eigenbasis supplied by Mathlib's spectral theorem. -/
def eigenData (hS : IsReversibleUniform P) : EigenData P where
  vec i := ⇑((isHermitian_of hS).eigenvectorBasis i)
  val := (isHermitian_of hS).eigenvalues
  orthonormal i j := by
    have := (isHermitian_of hS).eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at this
    have h := this i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm] using h
  eigen i := (isHermitian_of hS).mulVec_eigenvectorBasis i
  complete f := by
    have h := (isHermitian_of hS).eigenvectorBasis.sum_repr' ((WithLp.equiv 2 _).symm f)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Ω → ℝ)) h
    rw [map_sum] at h2
    simp only [map_smul, EuclideanSpace.inner_eq_star_dotProduct] at h2
    change _ = f at h2
    conv_lhs => rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    change (f ⬝ᵥ _) • _ = _
    rw [dotProduct_comm]
    rfl

/-- `λ₂(P)`: second largest eigenvalue of the symmetric matrix `P`, counted with
multiplicity, using Mathlib's eigenvalues of the Hermitian matrix `P`. -/
def lambdaTwo (hS : IsReversibleUniform P) : ℝ :=
  secondLargest (isHermitian_of hS).eigenvalues

/-- Rayleigh gap equals `1 - λ₂`. -/
theorem gap_eq_one_sub_lambdaTwo [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    gap P = 1 - lambdaTwo hS :=
  (eigenData hS).gap_eq hM hS

/-- Mean-zero eigenvalue set of `P` and of `I - P`. -/
def meanZeroEigenvalues (P : Kernel Ω) : Set ℝ :=
  {μ | ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = μ • g}

omit [DecidableEq Ω] in
theorem laplacian_one_eq (P : Kernel Ω) (g : Ω → ℝ) :
    laplacian 1 P g = g - applyKernel P g := by
  funext x; simp [laplacian]

/-- `λ₂` is the largest eigenvalue of `P` on the orthogonal complement of constants. -/
theorem lambdaTwo_isGreatest [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    IsGreatest (meanZeroEigenvalues P) (lambdaTwo hS) := by
  constructor
  · exact (eigenData hS).exists_eigvec_lam2 hM hS
  · rintro μ ⟨g, hg0, hg, hPg⟩
    have h := (eigenData hS).dot_applyKernel_le_lam2 hM hS hg0
    rw [hPg, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (dot_self_pos hg)

/-- `gap P` is the least eigenvalue of `I - P` on mean-zero functions. -/
theorem gap_isLeast_eigen [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    IsLeast {θ | ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ laplacian 1 P g = θ • g} (gap P) := by
  obtain ⟨hmem, hub⟩ := lambdaTwo_isGreatest hM hS
  rw [gap_eq_one_sub_lambdaTwo hM hS]
  constructor
  · obtain ⟨g, hg0, hg, hPg⟩ := hmem
    exact ⟨g, hg0, hg, by rw [laplacian_one_eq, hPg, sub_smul, one_smul]⟩
  · rintro θ ⟨g, hg0, hg, hL⟩
    have hPg : applyKernel P g = (1 - θ) • g := by
      rw [laplacian_one_eq] at hL
      rw [sub_smul, one_smul, ← hL]; abel
    have := hub ⟨g, hg0, hg, hPg⟩
    linarith

/-! ### Connectivity -/

/-- The support graph of `P` is connected. -/
def Connected (P : Kernel Ω) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => 0 < P a b) x y

omit [DecidableEq Ω] in
/-- Under connectivity, the fixed functions of `P` are exactly the constants. -/
theorem fixed_iff_const (hM : IsMarkov P) (hS : IsReversibleUniform P) (hC : Connected P)
    (f : Ω → ℝ) : applyKernel P f = f ↔ ∀ x y, f x = f y := by
  constructor
  · intro h
    have hsum := sum_sq_sub P hM hS f
    rw [h, sub_self, mul_zero] at hsum
    have hterm : ∀ x y, 0 < P x y → f x = f y := by
      intro x y hp
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg
        fun y _ => mul_nonneg (hM.nonneg x y) (sq_nonneg (f x - f y))).1 hsum x
        (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        mul_nonneg (hM.nonneg x y) (sq_nonneg (f x - f y))).1 h1 y (Finset.mem_univ _)
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hp.ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
        linarith
    intro x y
    induction hC x y with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hterm _ _ hbc)
  · intro h
    obtain ⟨x0⟩ | hE := isEmpty_or_nonempty Ω
    · funext x; exact (IsEmpty.false x).elim
    · obtain ⟨x0⟩ := hE
      have : f = fun _ => f x0 := funext fun x => h x x0
      rw [this, applyKernel_const P hM]

theorem lambdaTwo_lt_one [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hC : Connected P) : lambdaTwo hS < 1 := by
  obtain ⟨⟨g, hg0, hg, hPg⟩, -⟩ := lambdaTwo_isGreatest hM hS
  have hle : lambdaTwo hS ≤ 1 := (eigenData hS).lam2_le_one hM hS
  refine lt_of_le_of_ne hle fun h1 => hg ?_
  rw [h1, one_smul, fixed_iff_const hM hS hC] at hPg
  obtain ⟨x0⟩ := (inferInstance : Nonempty Ω)
  have hc : g = fun _ => g x0 := funext fun x => hPg x x0
  have hm := hg0
  rw [hc, mean_eq_zero_iff] at hm
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm' : (Fintype.card Ω : ℝ) * g x0 = 0 := by
    simpa [dotProduct] using hm
  have : g x0 = 0 := (mul_eq_zero.1 hm').resolve_left hcard
  rw [hc, this]; rfl

/-- Connectivity makes the gap positive. -/
theorem gap_pos [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hC : Connected P) : 0 < gap P := by
  rw [gap_eq_one_sub_lambdaTwo hM hS]; linarith [lambdaTwo_lt_one hM hS hC]

/-! ### Second moments and residuals -/

omit [DecidableEq Ω] in
theorem scaledLaplacian_eq (A N : ℝ) (P : Kernel Ω) (g : Ω → ℝ) :
    scaledLaplacian A N P g = (A / N) • (g - applyKernel P g) := by
  funext x; simp [scaledLaplacian, laplacian]; ring

/-- Second-moment lower bound: if `‖T f‖² ≥ c ⟨f, T f⟩` for every mean-zero `f`, where
`T = A(I-P)/N`, then `(A/N) gap ≥ c`. -/
theorem second_moment_gap [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hC : Connected P) {A N c : ℝ} (hAN : 0 < A / N)
    (h : ∀ f : Ω → ℝ, mean f = 0 →
      c * inner f (scaledLaplacian A N P f) ≤
        inner (scaledLaplacian A N P f) (scaledLaplacian A N P f)) :
    c ≤ A / N * gap P := by
  obtain ⟨⟨g, hg0, hg, hL⟩, -⟩ := gap_isLeast_eigen hM hS
  have hT : scaledLaplacian A N P g = (A / N * gap P) • g := by
    rw [scaledLaplacian_eq, ← laplacian_one_eq, hL, smul_smul]
  have hγ : 0 < A / N * gap P := mul_pos hAN (gap_pos hM hS hC)
  have hgg := dot_self_pos hg
  have h1 := h g hg0
  rw [hT, inner_eq_dot, inner_eq_dot, dotProduct_smul, smul_dotProduct, dotProduct_smul] at h1
  simp only [smul_eq_mul] at h1
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set γ := A / N * gap P
  have h2 : c * (γ * (g ⬝ᵥ g)) ≤ γ * (γ * (g ⬝ᵥ g)) := by
    have e1 : c * (γ * (g ⬝ᵥ g) / Fintype.card Ω) = c * (γ * (g ⬝ᵥ g)) / Fintype.card Ω := by
      ring
    rw [e1] at h1; exact (div_le_div_iff_of_pos_right hcard).1 h1
  exact le_of_mul_le_mul_right h2 (mul_pos hγ hgg)

/-- Residual bound for a finite family of mean-zero test functions: some eigenvalue `θ` of
`T = A(I-P)/N` with a mean-zero eigenvector satisfies `(θ-λ)² H ≤ Σ_b ‖(T-λ) f_b‖²`,
where `H = Σ_b ‖f_b‖²`. Norms use the uniform inner product; `θ = (A/N)(1-μ)` for a
mean-zero eigenvalue `μ` of `P`. -/
theorem centered_family_residual [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    {β : Type*} [Fintype β] (F : β → Ω → ℝ) (hF : ∀ b, mean (F b) = 0)
    (hH : 0 < ∑ b, inner (F b) (F b)) (A N lam : ℝ) :
    ∃ μ ∈ meanZeroEigenvalues P,
      (A / N * (1 - μ) - lam) ^ 2 * ∑ b, inner (F b) (F b) ≤
        ∑ b, inner (scaledLaplacian A N P (F b) - lam • F b)
          (scaledLaplacian A N P (F b) - lam • F b) := by
  set E := eigenData hS
  set s := A / N
  set c : β → Ω → ℝ := fun b i => E.vec i ⬝ᵥ F b
  set θ : Ω → ℝ := fun i => s * (1 - E.val i)
  have hr : ∀ b i, E.vec i ⬝ᵥ (scaledLaplacian A N P (F b) - lam • F b) = (θ i - lam) * c b i := by
    intro b i
    rw [scaledLaplacian_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sub,
      E.coeff_applyKernel hS]
    simp only [smul_eq_mul, θ, c]; ring
  set S := (Finset.univ : Finset Ω).filter fun i => ∃ b, c b i ≠ 0
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : ∑ b, inner (F b) (F b) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [inner_eq_dot, E.parseval]
      have : ∀ i, c b i = 0 := fun i => by
        by_contra h; exact hne (Finset.mem_univ i) ⟨b, h⟩
      simp [c] at this
      simp [this]
    linarith
  obtain ⟨i0, hi0S, hmin⟩ := Finset.exists_min_image S (fun i => (θ i - lam) ^ 2) hSne
  obtain ⟨b0, hb0⟩ := (Finset.mem_filter.1 hi0S).2
  refine ⟨E.val i0, E.exists_eigvec_of_coeff hM hS (hF b0) hb0, ?_⟩
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [inner_eq_dot, ← Finset.sum_div, ← mul_div_assoc]
  rw [div_le_div_iff_of_pos_right hcard, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [E.parseval (F b), E.parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hr]
  by_cases hc : c b i = 0
  · have hc0 : E.vec i ⬝ᵥ F b = 0 := hc
    rw [hc0, show c b i = 0 from hc]; simp
  · have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hc⟩)
    simp only [θ, s] at this ⊢
    change (A / N * (1 - E.val i0) - lam) ^ 2 * (c b i * c b i) ≤
      (A / N * (1 - E.val i) - lam) * c b i * ((A / N * (1 - E.val i) - lam) * c b i)
    nlinarith [mul_self_nonneg (c b i)]

/-- Under connectivity the eigenvalue from `centered_family_residual` is positive and at
least the normalized gap; hence `(A/N) gap ≤ λ + √R`, `R` the total residual ratio. -/
theorem gap_le_of_residual [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hC : Connected P) {A N : ℝ} (hAN : 0 < A / N)
    {β : Type*} [Fintype β] (F : β → Ω → ℝ) (hF : ∀ b, mean (F b) = 0)
    (hH : 0 < ∑ b, inner (F b) (F b)) (lam : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ A / N * gap P ≤ θ ∧
      (∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ scaledLaplacian A N P g = θ • g) ∧
      |θ - lam| ≤ Real.sqrt ((∑ b, inner (scaledLaplacian A N P (F b) - lam • F b)
          (scaledLaplacian A N P (F b) - lam • F b)) / ∑ b, inner (F b) (F b)) ∧
      A / N * gap P ≤ lam + Real.sqrt ((∑ b, inner (scaledLaplacian A N P (F b) - lam • F b)
          (scaledLaplacian A N P (F b) - lam • F b)) / ∑ b, inner (F b) (F b)) := by
  obtain ⟨μ, ⟨g, hg0, hg, hPg⟩, hres⟩ := centered_family_residual hM hS F hF hH A N lam
  set θ := A / N * (1 - μ)
  have hLg : laplacian 1 P g = (1 - μ) • g := by
    rw [laplacian_one_eq, hPg, sub_smul, one_smul]
  have hgap : gap P ≤ 1 - μ := (gap_isLeast_eigen hM hS).2 ⟨g, hg0, hg, hLg⟩
  have h1 : A / N * gap P ≤ θ := mul_le_mul_of_nonneg_left hgap hAN.le
  have h2 : 0 < θ := lt_of_lt_of_le (mul_pos hAN (gap_pos hM hS hC)) h1
  have h3 : |θ - lam| ≤ Real.sqrt ((∑ b, inner (scaledLaplacian A N P (F b) - lam • F b)
      (scaledLaplacian A N P (F b) - lam • F b)) / ∑ b, inner (F b) (F b)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hH).2 hres)
  refine ⟨θ, h2, h1, ⟨g, hg0, hg, ?_⟩, h3, ?_⟩
  · funext x; simp [scaledLaplacian_eq, hPg, θ]; ring
  · linarith [le_abs_self (θ - lam)]

/-! ### Total variation for lazy kernels -/

/-- `t`-step kernel, the `t`-th matrix power. -/
def kernelPow (P : Kernel Ω) (t : ℕ) : Kernel Ω := fun x y => ((Matrix.of P) ^ t) x y

theorem applyKernel_kernelPow_zero (f : Ω → ℝ) : applyKernel (kernelPow P 0) f = f := by
  change (Matrix.of P ^ 0) *ᵥ f = f
  simp

theorem applyKernel_kernelPow_succ (t : ℕ) (f : Ω → ℝ) :
    applyKernel (kernelPow P (t + 1)) f = applyKernel P (applyKernel (kernelPow P t) f) := by
  change (Matrix.of P ^ (t + 1)) *ᵥ f = Matrix.of P *ᵥ ((Matrix.of P ^ t) *ᵥ f)
  rw [pow_succ', mulVec_mulVec]

theorem kernelPow_symm (hS : IsReversibleUniform P) (t : ℕ) (x y : Ω) :
    kernelPow P t x y = kernelPow P t y x := by
  have hT : (Matrix.of P)ᵀ = Matrix.of P := by ext i j; simp [hS j i]
  have := congrFun (congrFun (congrArg (fun M : Matrix Ω Ω ℝ => M) (transpose_pow (Matrix.of P) t)) y) x
  simp only [kernelPow]
  rw [hT] at this
  simpa [transpose_apply] using this

theorem applyKernel_kernelPow_const (hM : IsMarkov P) (t : ℕ) (a : ℝ) :
    applyKernel (kernelPow P t) (fun _ => a) = fun _ => a := by
  induction t with
  | zero => exact applyKernel_kernelPow_zero _
  | succ t ih => rw [applyKernel_kernelPow_succ, ih, applyKernel_const P hM]

/-- One lazy step contracts mean-zero functions by `λ₂`. -/
theorem dot_applyKernel_sq_le [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) {h : Ω → ℝ} (hh : mean h = 0) :
    applyKernel P h ⬝ᵥ applyKernel P h ≤ lambdaTwo hS ^ 2 * (h ⬝ᵥ h) := by
  set E := eigenData hS
  rw [E.parseval (applyKernel P h), E.parseval h h, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [E.coeff_applyKernel hS]
  by_cases hc : E.vec i ⬝ᵥ h = 0
  · simp [hc]
  · have h1 := E.val_le_lam2 hM hS hh hc
    have h0 := E.val_nonneg hM hS hL i
    have : E.val i ^ 2 ≤ lambdaTwo hS ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith [mul_self_nonneg (E.vec i ⬝ᵥ h)]

omit [DecidableEq Ω] in
theorem mean_applyKernel (hM : IsMarkov P) (hS : IsReversibleUniform P) [Nonempty Ω]
    {h : Ω → ℝ} (hh : mean h = 0) : mean (applyKernel P h) = 0 := by
  rw [mean_eq_zero_iff, ones_dot_applyKernel P hM hS, ← mean_eq_zero_iff]; exact hh

theorem dot_kernelPow_le [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) {h : Ω → ℝ} (hh : mean h = 0) (t : ℕ) :
    mean (applyKernel (kernelPow P t) h) = 0 ∧
    applyKernel (kernelPow P t) h ⬝ᵥ applyKernel (kernelPow P t) h ≤
      (lambdaTwo hS ^ t) ^ 2 * (h ⬝ᵥ h) := by
  induction t with
  | zero => simp [applyKernel_kernelPow_zero, hh]
  | succ t ih =>
    rw [applyKernel_kernelPow_succ]
    refine ⟨mean_applyKernel hM hS ih.1, ?_⟩
    have := dot_applyKernel_sq_le hM hS hL ih.1
    calc _ ≤ lambdaTwo hS ^ 2 * (applyKernel (kernelPow P t) h ⬝ᵥ
          applyKernel (kernelPow P t) h) := this
      _ ≤ lambdaTwo hS ^ 2 * ((lambdaTwo hS ^ t) ^ 2 * (h ⬝ᵥ h)) :=
          mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
      _ = _ := by ring

/-- Worst-start total variation bound for a lazy symmetric Markov kernel:
`TV(P^t(x,·), π) ≤ √|Ω| exp(-t gap) / 2` for every start `x` and every `t`. -/
theorem tv_le [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) (x : Ω) (t : ℕ) :
    tv (kernelPow P t x) uniform ≤
      Real.sqrt (Fintype.card Ω) * Real.exp (-(t * gap P)) / 2 := by
  set M : ℝ := (Fintype.card Ω : ℝ)
  have hMpos : 0 < M := by simp only [M]; exact_mod_cast Fintype.card_pos
  set h : Ω → ℝ := fun z => (if z = x then 1 else 0) - 1 / M
  have hh : mean h = 0 := by
    rw [mean_eq_zero_iff]
    simp only [h, dotProduct, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [M]
  have hhh : h ⬝ᵥ h ≤ 1 := by
    have e : h ⬝ᵥ h = 1 - 1 / M := by
      simp only [h, dotProduct]
      have : ∀ z, ((if z = x then (1 : ℝ) else 0) - 1 / M) * ((if z = x then 1 else 0) - 1 / M)
          = (if z = x then 1 - 2 / M else 0) + 1 / M ^ 2 := by
        intro z; by_cases hz : z = x <;> simp [hz] <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp; ring
    rw [e]; have : 0 ≤ 1 / M := by positivity
    linarith
  set w := applyKernel (kernelPow P t) h
  have hw : ∀ y, kernelPow P t x y - uniform y = w y := by
    intro y
    have hrow := congrFun (applyKernel_kernelPow_const (P := P) hM t 1) y
    simp only [w, h, applyKernel, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, uniform] at hrow ⊢
    rw [kernelPow_symm hS t x y, ← Finset.sum_mul, hrow]
    simp [M]
  obtain ⟨-, hw2⟩ := dot_kernelPow_le hM hS hL hh t
  have hl0 : 0 ≤ lambdaTwo hS := (eigenData hS).lam2_nonneg hM hS hL
  have hww : w ⬝ᵥ w ≤ (lambdaTwo hS ^ t) ^ 2 :=
    hw2.trans (by nlinarith [sq_nonneg (lambdaTwo hS ^ t)])
  -- Cauchy–Schwarz
  have hcs : (∑ y, |w y|) ^ 2 ≤ M * (w ⬝ᵥ w) := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Ω)) (f := fun y => |w y|)
    simpa [dotProduct, sq_abs, sq, M] using this
  have hsum : ∑ y, |w y| ≤ Real.sqrt M * lambdaTwo hS ^ t := by
    rw [← Real.sqrt_sq (pow_nonneg hl0 t), ← Real.sqrt_mul hMpos.le]
    apply Real.le_sqrt_of_sq_le
    exact hcs.trans (mul_le_mul_of_nonneg_left hww hMpos.le)
  have hexp : lambdaTwo hS ^ t ≤ Real.exp (-(t * gap P)) := by
    have h1 : lambdaTwo hS ≤ Real.exp (-gap P) := by
      have := Real.add_one_le_exp (-gap P)
      rw [gap_eq_one_sub_lambdaTwo hM hS] at this ⊢; linarith
    calc lambdaTwo hS ^ t ≤ Real.exp (-gap P) ^ t := pow_le_pow_left₀ hl0 h1 t
      _ = Real.exp (-(t * gap P)) := by rw [← Real.exp_nat_mul]; ring_nf
  have htv : tv (kernelPow P t x) uniform = (∑ y, |w y|) / 2 := by
    simp only [tv]; congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [hw y]
  rw [htv]
  have : Real.sqrt M * lambdaTwo hS ^ t ≤ Real.sqrt M * Real.exp (-(t * gap P)) :=
    mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
  linarith

end
end RHM.Spectrum
