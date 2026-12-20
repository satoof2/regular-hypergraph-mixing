import RHM.Spectrum.Quadratic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Rayleigh gap from an arbitrary orthonormal eigenbasis.
`EigenData P` is any orthonormal eigenbasis of `P` for the counting dot product,
indexed by `Ω` itself. Statements proved from an arbitrary `E` do not depend on the
choice of basis. -/
namespace RHM.Spectrum
open Matrix Finset

noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- An orthonormal eigenbasis of the kernel `P` (counting dot product). -/
structure EigenData (P : Kernel Ω) where
  vec : Ω → Ω → ℝ
  val : Ω → ℝ
  orthonormal : ∀ i j, vec i ⬝ᵥ vec j = if i = j then 1 else 0
  eigen : ∀ i, applyKernel P (vec i) = val i • vec i
  complete : ∀ f : Ω → ℝ, f = ∑ i, (vec i ⬝ᵥ f) • vec i

/-- Second largest value counted with multiplicity: the largest `min (μ i) (μ j)` over
distinct indices. Equals `0` by convention when `Ω` has fewer than two points. -/
def secondLargest (μ : Ω → ℝ) : ℝ :=
  if h : (Finset.univ : Finset Ω).offDiag.Nonempty then
    (Finset.univ : Finset Ω).offDiag.sup' h (fun p => min (μ p.1) (μ p.2))
  else 0

theorem offDiag_nonempty [Nontrivial Ω] : (Finset.univ : Finset Ω).offDiag.Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
  exact ⟨(x, y), by simp [Finset.mem_offDiag, hxy]⟩

theorem min_le_secondLargest (μ : Ω → ℝ) {i j : Ω} (hij : i ≠ j) :
    min (μ i) (μ j) ≤ secondLargest μ := by
  have hm : (i, j) ∈ (Finset.univ : Finset Ω).offDiag := by simp [Finset.mem_offDiag, hij]
  have h : (Finset.univ : Finset Ω).offDiag.Nonempty := ⟨_, hm⟩
  rw [secondLargest, dif_pos h]
  exact Finset.le_sup' (fun p : Ω × Ω => min (μ p.1) (μ p.2)) hm

theorem exists_secondLargest [Nontrivial Ω] (μ : Ω → ℝ) :
    ∃ i j, i ≠ j ∧ secondLargest μ = min (μ i) (μ j) := by
  rw [secondLargest, dif_pos offDiag_nonempty]
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' (offDiag_nonempty (Ω := Ω))
    (fun p : Ω × Ω => min (μ p.1) (μ p.2))
  exact ⟨p.1, p.2, (Finset.mem_offDiag.1 hp).2.2, he⟩

variable {P : Kernel Ω}

namespace EigenData
variable (E : EigenData P)

theorem sum_smul_dot (c : Ω → ℝ) (g : Ω → ℝ) :
    (∑ i, c i • E.vec i) ⬝ᵥ g = ∑ i, c i * (E.vec i ⬝ᵥ g) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- Parseval identity. -/
theorem parseval (f g : Ω → ℝ) :
    f ⬝ᵥ g = ∑ i, (E.vec i ⬝ᵥ f) * (E.vec i ⬝ᵥ g) := by
  conv_lhs => rw [E.complete f]
  rw [E.sum_smul_dot]

theorem vec_ne_zero (i : Ω) : E.vec i ≠ 0 := by
  intro h
  have := E.orthonormal i i
  simp [h] at this

theorem coeff_applyKernel (hS : IsReversibleUniform P) (f : Ω → ℝ) (i : Ω) :
    E.vec i ⬝ᵥ applyKernel P f = E.val i * (E.vec i ⬝ᵥ f) := by
  rw [dot_applyKernel P hS, E.eigen, smul_dotProduct, smul_eq_mul]

theorem val_eq_dot (i : Ω) : E.val i = E.vec i ⬝ᵥ applyKernel P (E.vec i) := by
  rw [E.eigen, dotProduct_smul, smul_eq_mul, E.orthonormal]; simp

theorem val_le_one (hM : IsMarkov P) (hS : IsReversibleUniform P) (i : Ω) : E.val i ≤ 1 := by
  have h := dot_applyKernel_le P hM hS (E.vec i)
  rw [← E.val_eq_dot, E.orthonormal] at h
  simpa using h

theorem val_nonneg (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) (i : Ω) : 0 ≤ E.val i := by
  rw [E.val_eq_dot]; exact dot_applyKernel_nonneg_of_lazy P hM hS hL _

/-- Eigenvectors with eigenvalue different from one are orthogonal to constants. -/
theorem ones_coeff_eq_zero (hM : IsMarkov P) (hS : IsReversibleUniform P) {i : Ω}
    (h : E.val i ≠ 1) : E.vec i ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have h1 := E.coeff_applyKernel hS (fun _ => (1 : ℝ)) i
  rw [applyKernel_const P hM] at h1
  have : (1 - E.val i) * (E.vec i ⬝ᵥ fun _ => (1 : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd (by linarith) h
  · exact h2

/-- The relevant second eigenvalue. -/
abbrev lam2 : ℝ := secondLargest E.val

theorem lam2_le_one [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    E.lam2 ≤ 1 := by
  obtain ⟨i, j, _, h⟩ := exists_secondLargest E.val
  rw [lam2, h]; exact (min_le_left _ _).trans (E.val_le_one hM hS i)

theorem lam2_nonneg [Nontrivial Ω] (hM : IsMarkov P)
    (hS : IsReversibleUniform P) (hL : ∀ x, 1 / 2 ≤ P x x) : 0 ≤ E.lam2 := by
  obtain ⟨i, j, _, h⟩ := exists_secondLargest E.val
  rw [lam2, h]; exact le_min (E.val_nonneg hM hS hL i) (E.val_nonneg hM hS hL j)

/-- A mean-zero vector only meets eigenvalues at most `lam2`. -/
theorem val_le_lam2 [Nonempty Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    {f : Ω → ℝ} (hf : mean f = 0) {i : Ω} (hc : E.vec i ⬝ᵥ f ≠ 0) : E.val i ≤ E.lam2 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) E.val
    Finset.univ_nonempty
  by_cases hii : i = i0
  · subst hii
    by_contra hlt
    push_neg at hlt
    have hz : ∀ j, j ≠ i → E.vec j ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
      intro j hj
      apply E.ones_coeff_eq_zero hM hS
      have h1 : E.val j ≤ E.lam2 := by
        have := min_le_secondLargest E.val hj.symm
        rwa [min_eq_right (hi0 j (Finset.mem_univ _))] at this
      have h2 := E.val_le_one hM hS i
      intro h3; linarith
    have hpar := E.parseval (fun _ => (1 : ℝ)) f
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul])
      (by simp), (mean_eq_zero_iff f).1 hf] at hpar
    have hi1 : E.vec i ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
      rcases mul_eq_zero.1 hpar.symm with h | h
      · exact h
      · exact absurd h hc
    have hone := E.parseval (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), hi1,
      zero_mul] at hone
    have : (0 : ℝ) < (fun _ : Ω => (1 : ℝ)) ⬝ᵥ (fun _ : Ω => (1 : ℝ)) := by
      have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
      simpa [dotProduct] using this
    linarith
  · have := min_le_secondLargest E.val (Ne.symm hii)
    rwa [min_eq_right (hi0 i (Finset.mem_univ _))] at this

/-- Rayleigh bound on the orthogonal complement of constants. -/
theorem dot_applyKernel_le_lam2 [Nonempty Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    {f : Ω → ℝ} (hf : mean f = 0) : f ⬝ᵥ applyKernel P f ≤ E.lam2 * (f ⬝ᵥ f) := by
  rw [E.parseval f (applyKernel P f), E.parseval f f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [E.coeff_applyKernel hS]
  by_cases hc : E.vec i ⬝ᵥ f = 0
  · simp [hc]
  · have := E.val_le_lam2 hM hS hf hc
    nlinarith [sq_nonneg (E.vec i ⬝ᵥ f)]

private theorem two_eigvec [Nonempty Ω] {k l : Ω} (hkl : k ≠ l) (μ : ℝ)
    (hk : E.val k = μ) (hl : E.val l = μ) :
    ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = μ • g := by
  set a := E.vec l ⬝ᵥ (fun _ => (1 : ℝ))
  set b := E.vec k ⬝ᵥ (fun _ => (1 : ℝ))
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨E.vec k, ?_, E.vec_ne_zero k, by rw [E.eigen, hk]⟩
    rw [mean_eq_zero_iff, dotProduct_comm]; exact hab.2
  · refine ⟨a • E.vec k - b • E.vec l, ?_, ?_, ?_⟩
    · rw [mean_eq_zero_iff, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_comm _ (E.vec k), dotProduct_comm _ (E.vec l)]
      simp only [smul_eq_mul]; ring
    · intro h0
      have h := congrArg (fun g => g ⬝ᵥ g) h0
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, E.orthonormal, hkl, hkl.symm, if_true, if_false, zero_dotProduct] at h
      have : a ^ 2 + b ^ 2 = 0 := by nlinarith
      apply hab
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · rw [applyKernel_sub, applyKernel_smul, applyKernel_smul, E.eigen, E.eigen, hk, hl,
        smul_sub, smul_comm a μ, smul_comm b μ]

/-- The value `lam2` has an eigenvector orthogonal to constants. -/
theorem exists_eigvec_lam2 [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = E.lam2 • g := by
  have : Nonempty Ω := inferInstance
  obtain ⟨i, j, hij, h⟩ := exists_secondLargest E.val
  -- choose `k` attaining the minimum and `l` the other index
  obtain ⟨k, l, hkl, hk, hlk⟩ : ∃ k l, k ≠ l ∧ E.val k = E.lam2 ∧ E.lam2 ≤ E.val l := by
    rcases le_total (E.val i) (E.val j) with hle | hle
    · exact ⟨i, j, hij, by rw [lam2, h, min_eq_left hle], by rw [lam2, h, min_eq_left hle]; exact hle⟩
    · exact ⟨j, i, hij.symm, by rw [lam2, h, min_eq_right hle],
        by rw [lam2, h, min_eq_right hle]; exact hle⟩
  by_cases h1 : E.val k = 1
  · have hl1 : E.val l = 1 := le_antisymm (E.val_le_one hM hS l) (by linarith)
    exact E.two_eigvec hkl E.lam2 hk (by linarith)
  · refine ⟨E.vec k, ?_, E.vec_ne_zero k, by rw [E.eigen, hk]⟩
    rw [mean_eq_zero_iff, dotProduct_comm]; exact E.ones_coeff_eq_zero hM hS h1

/-- Every coefficient of a mean-zero vector is carried by an eigenvalue that has an
eigenvector orthogonal to constants. -/
theorem exists_eigvec_of_coeff [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P)
    {f : Ω → ℝ} (hf : mean f = 0) {i : Ω} (hc : E.vec i ⬝ᵥ f ≠ 0) :
    ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = E.val i • g := by
  by_cases h1 : E.val i = 1
  · have h2 := E.val_le_lam2 hM hS hf hc
    have h3 := E.lam2_le_one hM hS
    have : E.val i = E.lam2 := by linarith
    rw [this]; exact E.exists_eigvec_lam2 hM hS
  · refine ⟨E.vec i, ?_, E.vec_ne_zero i, E.eigen i⟩
    rw [mean_eq_zero_iff, dotProduct_comm]; exact E.ones_coeff_eq_zero hM hS h1

end EigenData

/-- The Rayleigh set whose infimum defines `gap`. -/
def gapSet (P : Kernel Ω) : Set ℝ :=
  {a : ℝ | ∃ f : Observable Ω, mean f = 0 ∧ inner f f = 1 ∧
    a = inner f (laplacian 1 P f)}

omit [DecidableEq Ω] in
theorem gap_eq_sInf (P : Kernel Ω) : gap P = sInf (gapSet P) := rfl

omit [DecidableEq Ω] in
theorem inner_laplacian_one (P : Kernel Ω) (f : Ω → ℝ) :
    inner f (laplacian 1 P f) = (f ⬝ᵥ f - f ⬝ᵥ applyKernel P f) / Fintype.card Ω := by
  rw [inner_eq_dot]
  congr 1
  simp [laplacian, dotProduct, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq Ω] in
theorem mem_gapSet_iff [Nonempty Ω] (P : Kernel Ω) {a : ℝ} :
    a ∈ gapSet P ↔ ∃ f : Ω → ℝ, mean f = 0 ∧ f ⬝ᵥ f = Fintype.card Ω ∧
      a = 1 - (f ⬝ᵥ applyKernel P f) / Fintype.card Ω := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rintro ⟨f, h0, h1, ha⟩
    rw [inner_eq_dot, div_eq_one_iff_eq hc] at h1
    refine ⟨f, h0, h1, ?_⟩
    rw [ha, inner_laplacian_one, h1, sub_div, div_self hc]
  · rintro ⟨f, h0, h1, ha⟩
    refine ⟨f, h0, ?_, ?_⟩
    · rw [inner_eq_dot, h1, div_self hc]
    · rw [ha, inner_laplacian_one, h1, sub_div, div_self hc]

omit [DecidableEq Ω] in
theorem dot_self_pos {g : Ω → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
  have h1 : g ⬝ᵥ g ≠ 0 := fun h => hg (dotProduct_self_eq_zero.1 h)
  have h2 : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun x _ => mul_self_nonneg (g x)
  exact lt_of_le_of_ne h2 (Ne.symm h1)

omit [DecidableEq Ω] in
/-- Each nonzero mean-zero vector contributes its Rayleigh quotient to `gapSet`. -/
theorem rayleigh_mem_gapSet [Nonempty Ω] (P : Kernel Ω) {g : Ω → ℝ} (hg0 : mean g = 0)
    (hg : g ≠ 0) : 1 - (g ⬝ᵥ applyKernel P g) / (g ⬝ᵥ g) ∈ gapSet P := by
  have hpos : 0 < g ⬝ᵥ g := dot_self_pos hg
  have hM : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set s := Real.sqrt (Fintype.card Ω / (g ⬝ᵥ g))
  have hs2 : s ^ 2 = Fintype.card Ω / (g ⬝ᵥ g) := Real.sq_sqrt (by positivity)
  rw [mem_gapSet_iff]
  refine ⟨s • g, ?_, ?_, ?_⟩
  · rw [mean_eq_zero_iff, dotProduct_smul, (mean_eq_zero_iff g).1 hg0, smul_zero]
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs2]
    field_simp
  · rw [applyKernel_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, hs2]
    field_simp
    ring

omit [DecidableEq Ω] in
theorem gapSet_nonneg (hM : IsMarkov P) (hS : IsReversibleUniform P) {a : ℝ}
    (ha : a ∈ gapSet P) : 0 ≤ a := by
  obtain ⟨f, -, -, rfl⟩ := ha
  rw [inner_laplacian_one]
  exact div_nonneg (by linarith [dot_applyKernel_le P hM hS f]) (Nat.cast_nonneg _)

omit [DecidableEq Ω] in
theorem gapSet_bddBelow (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    BddBelow (gapSet P) := ⟨0, fun _ ha => gapSet_nonneg hM hS ha⟩

theorem gap_nonneg [Nontrivial Ω] (hM : IsMarkov P) (hS : IsReversibleUniform P) :
    0 ≤ gap P := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
  classical
  -- a nonzero mean-zero vector
  set g : Ω → ℝ := fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)
  have hg0 : mean g = 0 := by
    rw [mean_eq_zero_iff]; simp [g, dotProduct, Finset.sum_sub_distrib]
  have hg : g ≠ 0 := fun h => by
    have := congrFun h x; simp [g, hxy] at this
  exact le_csInf ⟨_, rayleigh_mem_gapSet P hg0 hg⟩ fun _ ha => gapSet_nonneg hM hS ha

/-- `gap P` is `1 - lam2` for every orthonormal eigenbasis, and is attained. -/
theorem EigenData.gap_isLeast [Nontrivial Ω] (E : EigenData P) (hM : IsMarkov P)
    (hS : IsReversibleUniform P) : IsLeast (gapSet P) (1 - E.lam2) := by
  constructor
  · obtain ⟨g, hg0, hg, hPg⟩ := E.exists_eigvec_lam2 hM hS
    have hpos : g ⬝ᵥ g ≠ 0 := (dot_self_pos hg).ne'
    have := rayleigh_mem_gapSet P hg0 hg
    rwa [hPg, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hpos, mul_one] at this
  · intro a ha
    obtain ⟨f, h0, h1, rfl⟩ := (mem_gapSet_iff P).1 ha
    have := E.dot_applyKernel_le_lam2 hM hS h0
    rw [h1] at this
    have hM' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have : (f ⬝ᵥ applyKernel P f) / Fintype.card Ω ≤ E.lam2 := by
      rw [div_le_iff₀ hM']; exact this
    linarith

theorem EigenData.gap_eq [Nontrivial Ω] (E : EigenData P) (hM : IsMarkov P)
    (hS : IsReversibleUniform P) : gap P = 1 - E.lam2 :=
  (E.gap_isLeast hM hS).csInf_eq

end
end RHM.Spectrum
