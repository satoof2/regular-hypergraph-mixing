import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# RHM-26-1：一ブロックの異なる順序付き二席の積和

main.tex（7f61b43）L389-392、節「The signed contribution of a shared block」の恒等式

  Σ_{a ≠ a' ∈ B} z_a z_{a'} = (Σ_{a∈B} z_a)² − Σ_{a∈B} z_a².

有限ブロック `B : Finset ι` と実数列 `z : ι → ℝ` について、順序付き異なる二席の
積和を三つの形（`B.offDiag` 上の和、`a' ∈ B.erase a` の二重和、`a ≠ a'` で
絞った二重和）で示す。さらにブロック全体で総和した形と、そこから従う
下界 `Σ_B Σ_{a≠a'} z_a z_{a'} ≥ −Σ_B Σ_a z_a²`（対角一個分の損失）を併記する。
可換環一般で成り立つものは可換環で述べる。
-/

namespace RHM.Parts.P26S1

open Finset

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- 各 `a ∈ B` について `a' ∈ B.erase a` で総和した異なる二席の積和。 -/
theorem sum_erase_mul_eq (B : Finset ι) (z : ι → R) :
    (∑ a ∈ B, ∑ a' ∈ B.erase a, z a * z a') =
      (∑ a ∈ B, z a) ^ 2 - ∑ a ∈ B, z a ^ 2 := by
  have h : ∀ a ∈ B, z a * (∑ a' ∈ B, z a') =
      z a ^ 2 + ∑ a' ∈ B.erase a, z a * z a' := by
    intro a ha
    rw [mul_sum, ← add_sum_erase B _ ha, sq]
  rw [sq (∑ a ∈ B, z a), sum_mul, sum_congr rfl h, sum_add_distrib]
  ring

/-- `a ≠ a'` で絞った二重和の形。 -/
theorem sum_filter_ne_mul_eq (B : Finset ι) (z : ι → R) :
    (∑ a ∈ B, ∑ a' ∈ B with a' ≠ a, z a * z a') =
      (∑ a ∈ B, z a) ^ 2 - ∑ a ∈ B, z a ^ 2 := by
  rw [← sum_erase_mul_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_ne']

/-- 順序付き異なる二席の集合 `B.offDiag` 上の和の形（原稿の `Σ_{a≠a'∈B}`）。 -/
theorem sum_offDiag_mul_eq (B : Finset ι) (z : ι → R) :
    (∑ p ∈ B.offDiag, z p.1 * z p.2) =
      (∑ a ∈ B, z a) ^ 2 - ∑ a ∈ B, z a ^ 2 := by
  rw [← sum_filter_ne_mul_eq, offDiag, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun a' _ => ?_
  by_cases h : a = a' <;> simp [h, eq_comm]

/-- 有限なブロック族 `blocks` で総和した形（`shared` 式でブロックの平方を残す段）。 -/
theorem sum_blocks_offDiag_mul_eq {β : Type*} (blocks : Finset β) (B : β → Finset ι)
    (z : ι → R) :
    (∑ b ∈ blocks, ∑ p ∈ (B b).offDiag, z p.1 * z p.2) =
      (∑ b ∈ blocks, (∑ a ∈ B b, z a) ^ 2) - ∑ b ∈ blocks, ∑ a ∈ B b, z a ^ 2 := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun b _ => sum_offDiag_mul_eq (B b) z

/-- 実数で：異なる二席の積和は対角一個分 `−Σ z_a²` より下にならない。 -/
theorem sum_offDiag_mul_ge_neg (B : Finset ι) (z : ι → ℝ) :
    -(∑ a ∈ B, z a ^ 2) ≤ ∑ p ∈ B.offDiag, z p.1 * z p.2 := by
  rw [sum_offDiag_mul_eq]
  linarith [sq_nonneg (∑ a ∈ B, z a)]

/-- 実数でブロック族全体：`Σ_B Σ_{a≠a'} z_a z_{a'} ≥ −Σ_B Σ_a z_a²`。 -/
theorem sum_blocks_offDiag_mul_ge_neg {β : Type*} (blocks : Finset β) (B : β → Finset ι)
    (z : ι → ℝ) :
    -(∑ b ∈ blocks, ∑ a ∈ B b, z a ^ 2) ≤
      ∑ b ∈ blocks, ∑ p ∈ (B b).offDiag, z p.1 * z p.2 := by
  rw [← sum_neg_distrib]
  exact sum_le_sum fun b _ => sum_offDiag_mul_ge_neg (B b) z

end RHM.Parts.P26S1
