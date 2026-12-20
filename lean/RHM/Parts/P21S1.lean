import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# RHM-21-1：欠辺指標の積の包除展開

main.tex（7f61b43）L307（現 HEAD b152399 では L328）、式 (pattern) 直後の
「Expand absent-edge conditions by inclusion-exclusion」。存在を課す辺集合 `P` と欠辺を課す辺集合 `A`（互いに素）について

  ∏_{e∈P} X e · ∏_{e∈A} (1 - X e) = Σ_{S ⊆ A} (-1)^{|S|} ∏_{e∈P∪S} X e

を可換環で示し、予測値 `p^{|P|}(1-p)^{|A|}` の同じ展開と、重み付き平均
`T S = Σ_i w i ∏_{e∈S} X i e` についての誤差評価
`|平均 - p^{|P|}(1-p)^{|A|}| ≤ Σ_{S⊆A} |T (P∪S) - p^{|P∪S|}|` を与える。
-/

namespace RHM.Parts.P21S1

open Finset

variable {E R : Type*}

/-- 欠辺指標の積の部分集合交代和展開。 -/
theorem prod_one_sub_eq_sum_powerset [CommRing R] (A : Finset E) (X : E → R) :
    ∏ e ∈ A, (1 - X e) = ∑ S ∈ A.powerset, (-1 : R) ^ S.card * ∏ e ∈ S, X e := by
  classical
  have h : ∏ e ∈ A, (1 - X e) = ∏ e ∈ A, ((-X e) + 1) := by
    refine prod_congr rfl fun e _ => by ring
  rw [h, prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const_one, mul_one, prod_neg]

/-- 存在条件と欠辺条件の混合積の展開（`P` と `A` は互いに素）。 -/
theorem prod_present_absent [CommRing R] [DecidableEq E] {P A : Finset E}
    (hPA : Disjoint P A) (X : E → R) :
    (∏ e ∈ P, X e) * ∏ e ∈ A, (1 - X e)
      = ∑ S ∈ A.powerset, (-1 : R) ^ S.card * ∏ e ∈ P ∪ S, X e := by
  rw [prod_one_sub_eq_sum_powerset, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hdis : Disjoint P S := hPA.mono_right (mem_powerset.mp hS)
  rw [prod_union hdis]
  ring

/-- 予測値の展開：`p^{|P|}(1-p)^{|A|} = Σ_{S⊆A} (-1)^{|S|} p^{|P∪S|}`。 -/
theorem pow_mul_one_sub_pow_eq_sum [CommRing R] [DecidableEq E] {P A : Finset E}
    (hPA : Disjoint P A) (p : R) :
    p ^ P.card * (1 - p) ^ A.card
      = ∑ S ∈ A.powerset, (-1 : R) ^ S.card * p ^ (P ∪ S).card := by
  have := prod_present_absent hPA (fun _ : E => p)
  simpa only [prod_const] using this

/-- 重み付き平均への線形化：`T S = Σ_i w i ∏_{e∈S} X i e` とおくと、
混合パターンの平均は `T (P∪S)` の交代和。 -/
theorem weighted_present_absent [CommRing R] [DecidableEq E] {ι : Type*}
    (I : Finset ι) (w : ι → R) (X : ι → E → R) {P A : Finset E}
    (hPA : Disjoint P A) :
    ∑ i ∈ I, w i * ((∏ e ∈ P, X i e) * ∏ e ∈ A, (1 - X i e))
      = ∑ S ∈ A.powerset, (-1 : R) ^ S.card *
          ∑ i ∈ I, w i * ∏ e ∈ P ∪ S, X i e := by
  simp_rw [prod_present_absent hPA, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun i _ => by ring

/-- 包除展開による誤差評価（ℝ）：任意の `T : Finset E → ℝ` について
`T` の混合交代和と予測値の差は各 `|T (P∪S) - p^{|P∪S|}|` の和で抑えられる。 -/
theorem abs_alt_sum_sub_pred_le [DecidableEq E] {P A : Finset E}
    (hPA : Disjoint P A) (T : Finset E → ℝ) (p : ℝ) :
    |∑ S ∈ A.powerset, (-1 : ℝ) ^ S.card * T (P ∪ S) - p ^ P.card * (1 - p) ^ A.card|
      ≤ ∑ S ∈ A.powerset, |T (P ∪ S) - p ^ (P ∪ S).card| := by
  rw [pow_mul_one_sub_pow_eq_sum hPA, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- 重み付き平均版の誤差評価。`T S = Σ_i w i ∏_{e∈S} X i e`。 -/
theorem abs_weighted_present_absent_sub_le [DecidableEq E] {ι : Type*}
    (I : Finset ι) (w : ι → ℝ) (X : ι → E → ℝ) {P A : Finset E}
    (hPA : Disjoint P A) (p : ℝ) :
    |∑ i ∈ I, w i * ((∏ e ∈ P, X i e) * ∏ e ∈ A, (1 - X i e))
        - p ^ P.card * (1 - p) ^ A.card|
      ≤ ∑ S ∈ A.powerset,
          |∑ i ∈ I, w i * ∏ e ∈ P ∪ S, X i e - p ^ (P ∪ S).card| := by
  rw [weighted_present_absent I w X hPA]
  exact abs_alt_sum_sub_pred_le hPA (fun G => ∑ i ∈ I, w i * ∏ e ∈ G, X i e) p

/-- 一様な誤差 `ε` があれば混合パターンの誤差は `2^{|A|} ε` 以下。 -/
theorem abs_weighted_present_absent_sub_le_of_forall [DecidableEq E] {ι : Type*}
    (I : Finset ι) (w : ι → ℝ) (X : ι → E → ℝ) {P A : Finset E}
    (hPA : Disjoint P A) (p ε : ℝ)
    (hε : ∀ S ⊆ A, |∑ i ∈ I, w i * ∏ e ∈ P ∪ S, X i e - p ^ (P ∪ S).card| ≤ ε) :
    |∑ i ∈ I, w i * ((∏ e ∈ P, X i e) * ∏ e ∈ A, (1 - X i e))
        - p ^ P.card * (1 - p) ^ A.card| ≤ 2 ^ A.card * ε := by
  refine (abs_weighted_present_absent_sub_le I w X hPA p).trans ?_
  calc _ ≤ ∑ _S ∈ A.powerset, ε :=
        sum_le_sum fun S hS => hε S (mem_powerset.mp hS)
    _ = 2 ^ A.card * ε := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

end RHM.Parts.P21S1
