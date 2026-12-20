import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# RHM-24-1：完全三席軌道上の K₃,₃ 局所交差項

main.tex（7f61b43）L369-377。三席 `{a,b,c}` の札を全六通り置換した配置を
`σ : Equiv.Perm (Fin 3)` で表し（`f σ` が配置 `x ∘ σ` での値）、席の互換 `t` による
勾配を `g_t(σ) = f σ - f (σ * t)` とする。六配置は偶奇に分かれ、各互換は反対側へ移すので
隣接グラフは K₃,₃。

* `energy f = Σ_σ Σ_t g_t(σ)²`（三互換の勾配平方和の六配置総和；軌道平均は `/6`）
* `cross f = Σ_σ Σ_{t ≠ s} g_t(σ) g_s(σ)`（順序付き異なる二互換の局所交差項）

主結果は有限恒等式
  `cross f = energy f / 2 + 3 (Σ_σ sign σ · f σ)²`
（行列恒等式 `L₃² − 3L₃ = 3vvᵀ` の二次形式版）と、その帰結 `cross f ≥ energy f / 2`。
席で書いた版 `crossSeat`（相異なる席 a,b,c について `u_a(b) u_a(c)`）も同じ値になる。
-/

namespace RHM.Parts.P24S1

open Equiv Finset

/-- 三席の三互換。 -/
def transp : Finset (Perm (Fin 3)) := {swap 0 1, swap 0 2, swap 1 2}

/-- 席の互換 `t` による勾配 `g_t(σ) = f σ − f (σ t)`。 -/
def grad (f : Perm (Fin 3) → ℝ) (t σ : Perm (Fin 3)) : ℝ := f σ - f (σ * t)

/-- 六配置での三互換の勾配平方和の総和（`S₃` の 6 倍）。 -/
def energy (f : Perm (Fin 3) → ℝ) : ℝ :=
  ∑ σ, ∑ t ∈ transp, grad f t σ ^ 2

/-- 順序付き異なる二互換の局所交差項の総和。 -/
def cross (f : Perm (Fin 3) → ℝ) : ℝ :=
  ∑ σ, ∑ t ∈ transp, ∑ s ∈ transp.erase t, grad f t σ * grad f s σ

/-- 席で書いた交差項：相異なる席 `a,b,c` で `u_a(b) u_a(c)`、`u_a(b) = g_{(a b)}`。 -/
def crossSeat (f : Perm (Fin 3) → ℝ) : ℝ :=
  ∑ σ, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then grad f (swap a b) σ * grad f (swap a c) σ else 0

/-- 偶奇符号ベクトルとの内積 `⟨v, f⟩`。 -/
def signPair (f : Perm (Fin 3) → ℝ) : ℝ :=
  ∑ σ, ((Perm.sign σ : ℤ) : ℝ) * f σ

/-- 二つの 3-巡回置換。 -/
def c₁ : Perm (Fin 3) := swap 0 1 * swap 0 2
def c₂ : Perm (Fin 3) := swap 0 2 * swap 0 1

lemma univ_eq : (Finset.univ : Finset (Perm (Fin 3))) =
    {1, swap 0 1, swap 0 2, swap 1 2, c₁, c₂} := by decide

/-- 互換による右乗法の表（全 15 通り、`decide` で検証）。 -/
lemma mul_table :
    (swap 0 1 : Perm (Fin 3)) * swap 0 1 = 1 ∧
    (swap 0 1 : Perm (Fin 3)) * swap 0 2 = c₁ ∧
    (swap 0 1 : Perm (Fin 3)) * swap 1 2 = c₂ ∧
    (swap 0 2 : Perm (Fin 3)) * swap 0 1 = c₂ ∧
    (swap 0 2 : Perm (Fin 3)) * swap 0 2 = 1 ∧
    (swap 0 2 : Perm (Fin 3)) * swap 1 2 = c₁ ∧
    (swap 1 2 : Perm (Fin 3)) * swap 0 1 = c₁ ∧
    (swap 1 2 : Perm (Fin 3)) * swap 0 2 = c₂ ∧
    (swap 1 2 : Perm (Fin 3)) * swap 1 2 = 1 ∧
    c₁ * swap 0 1 = swap 1 2 ∧
    c₁ * swap 0 2 = swap 0 1 ∧
    c₁ * swap 1 2 = swap 0 2 ∧
    c₂ * swap 0 1 = swap 0 2 ∧
    c₂ * swap 0 2 = swap 1 2 ∧
    c₂ * swap 1 2 = swap 0 1 := by decide

lemma sign_table :
    Perm.sign (swap (0 : Fin 3) 1) = -1 ∧ Perm.sign (swap (0 : Fin 3) 2) = -1 ∧
    Perm.sign (swap (1 : Fin 3) 2) = -1 ∧ Perm.sign c₁ = 1 ∧ Perm.sign c₂ = 1 := by decide

lemma swap_comm_table :
    swap (1 : Fin 3) 0 = swap 0 1 ∧ swap (2 : Fin 3) 0 = swap 0 2 ∧
    swap (2 : Fin 3) 1 = swap 1 2 := by decide

/-- 主恒等式：`cross f = energy f / 2 + 3 ⟨v, f⟩²`（`L₃² − 3L₃ = 3vvᵀ` の二次形式版）。 -/
theorem cross_eq (f : Perm (Fin 3) → ℝ) :
    cross f = energy f / 2 + 3 * signPair f ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := mul_table
  obtain ⟨s1, s2, s3, s4, s5⟩ := sign_table
  simp only [cross, energy, signPair, grad, transp, univ_eq]
  simp (config := {decide := true}) [Finset.sum_insert, Finset.erase_insert_eq_erase,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, s1, s2, s3, s4, s5]
  ring

/-- K₃,₃ の局所交差項は勾配平方和の半分以上（main.tex L373-377 の `‖L₃f‖² − S₃ ≥ S₃/2`）。 -/
theorem half_energy_le_cross (f : Perm (Fin 3) → ℝ) :
    energy f / 2 ≤ cross f := by
  rw [cross_eq]
  nlinarith [sq_nonneg (signPair f)]

/-- 軌道平均（六配置の一様平均）での同じ不等式：`S₃ = energy f / 6` として
局所交差項の平均 ≥ `S₃ / 2`。 -/
theorem half_energy_le_cross_mean (f : Perm (Fin 3) → ℝ) :
    (energy f / 6) / 2 ≤ cross f / 6 := by
  have := half_energy_le_cross f
  linarith

/-- 席表示の交差項は互換表示の交差項と一致する（順序付き異なる二互換 ↔ 共有席 a と順序付き b,c）。 -/
theorem crossSeat_eq_cross (f : Perm (Fin 3) → ℝ) : crossSeat f = cross f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := mul_table
  obtain ⟨w1, w2, w3⟩ := swap_comm_table
  simp only [crossSeat, cross, grad, transp, univ_eq, Fin.sum_univ_three]
  simp (config := {decide := true}) [Finset.sum_insert, Finset.erase_insert_eq_erase,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, w1, w2, w3]
  ring

/-- 席表示での帰結：`Σ_σ Σ_{a,b,c 相異} u_a(b) u_a(c) ≥ energy f / 2`。 -/
theorem half_energy_le_crossSeat (f : Perm (Fin 3) → ℝ) :
    energy f / 2 ≤ crossSeat f := by
  rw [crossSeat_eq_cross]; exact half_energy_le_cross f

/-- 勾配平方和は非負（各辺を両端から数えるので `energy f = 2⟨f, L₃f⟩`）。 -/
theorem energy_nonneg (f : Perm (Fin 3) → ℝ) : 0 ≤ energy f := by
  unfold energy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end RHM.Parts.P24S1
