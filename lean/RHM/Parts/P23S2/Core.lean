import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# RHM-23-2（先行部分）：四乗トレース展開の衝突計数

main.tex（親チケット23の参照 7f61b43 L313-332。現 HEAD b152399 では L346-351、式 (trace) の内点段落と直後の係数式）と報告07の衝突表・式 (C)。
「collisions including roots cost `O_{r,η}(1/n)` and the injective average has coefficient
`(1+O_r(1/n))/p^4`」の有限版。

`ι` を自由座標（スロット）の有限型、`α` を頂点の有限型、`roots : Finset α` を固定根とする。
良いタプルは単射かつ根を避けるもの。悪いタプル（少なくとも一対が一致するか根に当たる）の個数を

  `#bad ≤ (choose L 2 + L h) n^(L-1)`（`L = card ι`, `n = card α`, `h = #roots`）

で抑え、良いタプル数が降冪 `(n-h)_L` に等しいことを示す。`L = 4r`, `α = Fin n` への特殊化と、
正規化後の式 (C) `H n^(4r-1)/(((r-1)!)^4 N^4) = H/(n p^4)` および単射項係数
`a_h = (n-h)_{4r}/(((r-1)!)^4 N^4)` の評価 `0 ≤ p⁻⁴ - a_h ≤ H/(n p^4)` を与える。
`N = n q`、`p = (r-1)! q / n^(r-1)` は引数の等式として受け取る。
-/

namespace RHM.Parts.P23S2

open Finset

section General

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- 良いタプル：単射で、どの座標も根に当たらない。 -/
def Good (roots : Finset α) (x : ι → α) : Prop :=
  Function.Injective x ∧ ∀ i, x i ∉ roots

instance (roots : Finset α) : DecidablePred (Good (ι := ι) roots) := fun x => by
  unfold Good; infer_instance

/-- `{k // k ≠ j}` の濃度。 -/
theorem card_subtype_ne (j : ι) : Fintype.card {k // k ≠ j} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

omit [DecidableEq α] in
/-- 座標 `j` の値が残りの座標で決まる性質を満たすタプルは高々 `n^(L-1)` 個。 -/
theorem card_filter_le_of_determined (j : ι) (P : (ι → α) → Prop) [DecidablePred P]
    (hdet : ∀ x y, P x → P y → (∀ k, k ≠ j → x k = y k) → x = y) :
    (univ.filter P).card ≤ Fintype.card α ^ (Fintype.card ι - 1) := by
  classical
  have h := Finset.card_le_card_of_injOn (s := univ.filter P)
    (t := (univ : Finset ({k // k ≠ j} → α))) (fun x k => x k.1)
    (fun _ _ => mem_univ _) (by
      intro x hx y hy hxy
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      exact hdet x y hx hy (fun k hk => congrFun hxy ⟨k, hk⟩))
  simpa [Fintype.card_fun, card_subtype_ne] using h

/-- 二座標が一致するタプルは高々 `n^(L-1)` 個。 -/
theorem card_eq_pair_le {i j : ι} (hij : i ≠ j) :
    (univ.filter fun x : ι → α => x i = x j).card ≤
      Fintype.card α ^ (Fintype.card ι - 1) := by
  refine card_filter_le_of_determined j _ ?_
  intro x y hx hy hxy
  funext k
  by_cases hk : k = j
  · subst hk; rw [← hx, ← hy]; exact hxy i hij
  · exact hxy k hk

/-- 指定座標が指定頂点に当たるタプルは高々 `n^(L-1)` 個。 -/
theorem card_eq_root_le (i : ι) (a : α) :
    (univ.filter fun x : ι → α => x i = a).card ≤
      Fintype.card α ^ (Fintype.card ι - 1) := by
  refine card_filter_le_of_determined i _ ?_
  intro x y hx hy hxy
  funext k
  by_cases hk : k = i
  · subst hk; rw [hx, hy]
  · exact hxy k hk

/-- 悪いタプル数の合併上界：`#bad ≤ (choose L 2 + L h) n^(L-1)`。 -/
theorem card_bad_le (roots : Finset α) :
    (univ.filter fun x : ι → α => ¬ Good roots x).card ≤
      ((Fintype.card ι).choose 2 + Fintype.card ι * roots.card) *
        Fintype.card α ^ (Fintype.card ι - 1) := by
  classical
  set B := Fintype.card α ^ (Fintype.card ι - 1)
  let pairPart : Finset (ι → α) := (powersetCard 2 (univ : Finset ι)).biUnion
    (fun s => univ.filter fun x : ι → α => ∀ i ∈ s, ∀ j ∈ s, x i = x j)
  let rootPart : Finset (ι → α) := ((univ : Finset ι) ×ˢ roots).biUnion
    (fun ia => univ.filter fun x : ι → α => x ia.1 = ia.2)
  have hsub : (univ.filter fun x : ι → α => ¬ Good roots x) ⊆ pairPart ∪ rootPart := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, Good, not_and_or, not_forall,
      not_not] at hx
    rcases hx with hx | ⟨i, hi⟩
    · simp only [Function.Injective, not_forall] at hx
      obtain ⟨a, b, hab, hne⟩ := hx
      refine mem_union_left _ ?_
      simp only [pairPart, mem_biUnion, mem_powersetCard, subset_univ, true_and,
        mem_filter, mem_univ]
      refine ⟨{a, b}, card_pair hne, ?_⟩
      intro i hi j hj
      simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hab]
    · refine mem_union_right _ ?_
      simp only [rootPart, mem_biUnion, mem_product, mem_univ, true_and, mem_filter]
      exact ⟨(i, x i), hi, rfl⟩
  have hpair : pairPart.card ≤ (Fintype.card ι).choose 2 * B := by
    refine (card_biUnion_le).trans ?_
    have : ∀ s ∈ powersetCard 2 (univ : Finset ι),
        (univ.filter fun x : ι → α => ∀ i ∈ s, ∀ j ∈ s, x i = x j).card ≤ B := by
      intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.2
      refine le_trans (card_le_card ?_) (card_eq_pair_le hab)
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx a (by simp) b (by simp)
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    simp [card_powersetCard]
  have hroot : rootPart.card ≤ Fintype.card ι * roots.card * B := by
    refine (card_biUnion_le).trans ?_
    refine (sum_le_card_nsmul _ _ B (fun ia _ => card_eq_root_le ia.1 ia.2)).trans ?_
    simp [card_product]
  calc _ ≤ (pairPart ∪ rootPart).card := card_le_card hsub
    _ ≤ pairPart.card + rootPart.card := card_union_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hpair hroot

/-- 良いタプルと根を避ける埋め込みの同値。 -/
def goodEquiv (roots : Finset α) :
    {x : ι → α // Good roots x} ≃ (ι ↪ {a // a ∉ roots}) where
  toFun x := ⟨fun i => ⟨x.1 i, x.2.2 i⟩, fun _ _ h => x.2.1 (congrArg Subtype.val h)⟩
  invFun e := ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h), fun i => (e i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 良いタプル数は降冪 `(n-h)_L`。 -/
theorem card_good (roots : Finset α) :
    (univ.filter fun x : ι → α => Good roots x).card =
      (Fintype.card α - roots.card).descFactorial (Fintype.card ι) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (goodEquiv roots),
    Fintype.card_embedding_eq, Fintype.card_subtype_compl, Fintype.card_coe]

/-- 全タプル数の分解 `n^L = (n-h)_L + #bad`。 -/
theorem card_good_add_card_bad (roots : Finset α) :
    (Fintype.card α - roots.card).descFactorial (Fintype.card ι) +
      (univ.filter fun x : ι → α => ¬ Good roots x).card =
        Fintype.card α ^ Fintype.card ι := by
  rw [← card_good, filter_card_add_filter_neg_card_eq_card, card_univ, Fintype.card_fun]

/-- `n^L - (n-h)_L ≤ (choose L 2 + L h) n^(L-1)`（自然数）。 -/
theorem pow_sub_descFactorial_le (roots : Finset α) :
    Fintype.card α ^ Fintype.card ι -
        (Fintype.card α - roots.card).descFactorial (Fintype.card ι) ≤
      ((Fintype.card ι).choose 2 + Fintype.card ι * roots.card) *
        Fintype.card α ^ (Fintype.card ι - 1) := by
  rw [← card_good_add_card_bad roots, Nat.add_sub_cancel_left]
  exact card_bad_le roots

/-- 実数版：`0 ≤ n^L - (n-h)_L ≤ (choose L 2 + L h) n^(L-1)`。 -/
theorem real_pow_sub_descFactorial (roots : Finset α) :
    0 ≤ (Fintype.card α : ℝ) ^ Fintype.card ι -
        ((Fintype.card α - roots.card).descFactorial (Fintype.card ι) : ℕ) ∧
      (Fintype.card α : ℝ) ^ Fintype.card ι -
        ((Fintype.card α - roots.card).descFactorial (Fintype.card ι) : ℕ) ≤
      (((Fintype.card ι).choose 2 + Fintype.card ι * roots.card : ℕ) : ℝ) *
        (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) := by
  have h := card_good_add_card_bad (ι := ι) roots
  have hb := card_bad_le (ι := ι) roots
  have h' : ((Fintype.card α : ℝ)) ^ Fintype.card ι =
      ((Fintype.card α - roots.card).descFactorial (Fintype.card ι) : ℕ) +
        ((univ.filter fun x : ι → α => ¬ Good roots x).card : ℝ) := by
    exact_mod_cast h.symm
  have hb' : ((univ.filter fun x : ι → α => ¬ Good roots x).card : ℝ) ≤
      (((Fintype.card ι).choose 2 + Fintype.card ι * roots.card : ℕ) : ℝ) *
        (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast hb
  constructor
  · rw [h']; simp
  · rw [h']; linarith

/-- 和の分解：全タプル和 = 良い部分 + 衝突部分。衝突部分は各項 `|f x| ≤ M` なら
`(choose L 2 + L h) n^(L-1) M` 以下。 -/
theorem sum_eq_good_add_bad (roots : Finset α) (f : (ι → α) → ℝ) :
    ∑ x, f x = (∑ x ∈ univ.filter (Good roots), f x) +
      ∑ x ∈ univ.filter (fun x => ¬ Good roots x), f x :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem abs_sum_bad_le (roots : Finset α) (f : (ι → α) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) :
    |∑ x ∈ univ.filter (fun x => ¬ Good roots x), f x| ≤
      (((Fintype.card ι).choose 2 + Fintype.card ι * roots.card : ℕ) : ℝ) *
        (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * M := by
  have hb : ((univ.filter fun x : ι → α => ¬ Good roots x).card : ℝ) ≤
      (((Fintype.card ι).choose 2 + Fintype.card ι * roots.card : ℕ) : ℝ) *
        (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) := by
    exact_mod_cast card_bad_le roots
  calc _ ≤ ∑ x ∈ univ.filter (fun x => ¬ Good roots x), |f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ univ.filter (fun x => ¬ Good roots x), M := sum_le_sum fun x _ => hf x
    _ = ((univ.filter fun x : ι → α => ¬ Good roots x).card : ℝ) * M := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hM

end General

section FourR

/-- 報告07 衝突表の結論：`h` 個の根と `4r` 個の自由座標で、少なくとも一対が一致するか根に当たる
タプル数は `(choose (4r) 2 + 4r h) n^(4r-1)` 以下。 -/
theorem card_bad_fourR (r n : ℕ) (roots : Finset (Fin n)) :
    (univ.filter fun x : Fin (4 * r) → Fin n => ¬ Good roots x).card ≤
      ((4 * r).choose 2 + 4 * r * roots.card) * n ^ (4 * r - 1) := by
  simpa using card_bad_le (ι := Fin (4 * r)) roots

/-- 良い部分（単射・根回避）のタプル数は `(n-h)_{4r}`。 -/
theorem card_good_fourR (r n : ℕ) (roots : Finset (Fin n)) :
    (univ.filter fun x : Fin (4 * r) → Fin n => Good roots x).card =
      (n - roots.card).descFactorial (4 * r) := by
  simpa using card_good (ι := Fin (4 * r)) roots

/-- `n^(4r) - (n-h)_{4r} ≤ (choose (4r) 2 + 4r h) n^(4r-1)`。 -/
theorem pow_sub_descFactorial_fourR (r n : ℕ) (roots : Finset (Fin n)) :
    n ^ (4 * r) - (n - roots.card).descFactorial (4 * r) ≤
      ((4 * r).choose 2 + 4 * r * roots.card) * n ^ (4 * r - 1) := by
  simpa using pow_sub_descFactorial_le (ι := Fin (4 * r)) roots

/-- 衝突部分の絶対値：各項が `|f x| ≤ M` なら `(choose (4r) 2 + 4r h) n^(4r-1) M` 以下。 -/
theorem abs_sum_bad_fourR (r n : ℕ) (roots : Finset (Fin n))
    (f : (Fin (4 * r) → Fin n) → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    |∑ x ∈ univ.filter (fun x => ¬ Good roots x), f x| ≤
      (((4 * r).choose 2 + 4 * r * roots.card : ℕ) : ℝ) * (n : ℝ) ^ (4 * r - 1) * M := by
  simpa using abs_sum_bad_le (ι := Fin (4 * r)) roots f hM hf

/-- `N = n q`、`p = (r-1)! q / n^(r-1)` のとき `((r-1)!)^4 N^4 = p^4 n^(4r)`（`r ≥ 1`）。 -/
theorem fact_pow_N_eq (r : ℕ) (hr : 1 ≤ r) {n q N p : ℝ} (hn : n ≠ 0)
    (hN : N = n * q) (hp : p = (Nat.factorial (r - 1) : ℝ) * q / n ^ (r - 1)) :
    (Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4 = p ^ 4 * n ^ (4 * r) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp ⊢
  subst hN hp
  rw [div_pow, ← pow_mul]
  field_simp
  ring

/-- 式 (C)：正規化した衝突上界 `H n^(4r-1)/(((r-1)!)^4 N^4) = H/(n p^4)`（`r ≥ 1`, `n,q ≠ 0`）。 -/
theorem collision_normalized (r : ℕ) (hr : 1 ≤ r) {n q N p H : ℝ} (hn : n ≠ 0) (hq : q ≠ 0)
    (hN : N = n * q) (hp : p = (Nat.factorial (r - 1) : ℝ) * q / n ^ (r - 1)) :
    H * n ^ (4 * r - 1) / ((Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4) = H / (n * p ^ 4) := by
  rw [fact_pow_N_eq r hr hn hN hp]
  have hp0 : p ≠ 0 := by
    rw [hp]; have := Nat.factorial_pos (r - 1)
    exact div_ne_zero (mul_ne_zero (by positivity) hq) (pow_ne_zero _ hn)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have : 4 * (s + 1) = (4 * (s + 1) - 1) + 1 := by omega
  rw [this, pow_succ]
  field_simp
  ring

/-- 単射項の係数 `a_h = (n-h)_{4r}/(((r-1)!)^4 N^4)` について `0 ≤ p⁻⁴ - a_h ≤ H/(n p^4)`、
`H = choose (4r) 2 + 4r h`。`N = n q`、`p = (r-1)! q / n^(r-1)` は引数。 -/
theorem injective_coeff_bound (r n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) (roots : Finset (Fin n))
    {q N p : ℝ} (hq : 0 < q) (hN : N = n * q)
    (hp : p = (Nat.factorial (r - 1) : ℝ) * q / (n : ℝ) ^ (r - 1)) :
    0 ≤ (p ^ 4)⁻¹ - ((n - roots.card).descFactorial (4 * r) : ℝ) /
          ((Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4) ∧
      (p ^ 4)⁻¹ - ((n - roots.card).descFactorial (4 * r) : ℝ) /
          ((Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4) ≤
        (((4 * r).choose 2 + 4 * r * roots.card : ℕ) : ℝ) / ((n : ℝ) * p ^ 4) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp0 : 0 < p := by
    rw [hp]; have := Nat.factorial_pos (r - 1); positivity
  have hkey := fact_pow_N_eq r hr hn' hN hp
  have hC := collision_normalized r hr (H := (((4 * r).choose 2 + 4 * r * roots.card : ℕ) : ℝ))
    hn' hq.ne' hN hp
  rw [← hC, hkey]
  have hc : 0 < p ^ 4 * (n : ℝ) ^ (4 * r) := by positivity
  have hinv : (p ^ 4)⁻¹ = (n : ℝ) ^ (4 * r) / (p ^ 4 * (n : ℝ) ^ (4 * r)) := by
    field_simp
  rw [hinv, ← sub_div]
  obtain ⟨h0, h1⟩ := real_pow_sub_descFactorial (ι := Fin (4 * r)) roots
  simp only [Fintype.card_fin] at h0 h1
  exact ⟨div_nonneg h0 hc.le, div_le_div_of_nonneg_right h1 hc.le⟩

end FourR

/-- Occupancy factor in the presence-edge expansion (handoff, first table). -/
def fFactor (p x y : ℝ) : ℝ := (1 - x) * (1 - y) - (1 - p) ^ 2

/-- The four choices are constant, first edge, second edge, both edges. -/
theorem fFactor_expand (p x y : ℝ) :
    fFactor p x y = (2 * p - p ^ 2) - x - y + x * y := by
  unfold fFactor
  ring

/-- Independent-density substitution cancels each F factor. -/
theorem fFactor_density (p : ℝ) : fFactor p p p = 0 := by
  unfold fFactor
  ring

/-- The four mandatory input edges contribute p^4; the F main term vanishes. -/
theorem f_fourCycle_density (p : ℝ) :
    p ^ 4 * ((2 * p - p ^ 2) - p - p + p * p) ^ 4 = 0 := by
  ring

/-- The corresponding independent-density main term for G vanishes. -/
theorem g_fourCycle_density (p : ℝ) : p ^ 4 * (p - p) ^ 4 = 0 := by
  ring


/-- A four-cycle expansion with `m` choices per factor. The concentration
input is on each expanded pattern, before summing over choices. -/
theorem fourCycle_error_bound (m : ℕ)
    (c T D : (Fin 4 → Fin m) → ℝ) (ε : ℝ)
    (hc : ∀ a, |c a| ≤ 1)
    (hε : ∀ a, |T a - D a| ≤ ε)
    (hcenter : ∑ a, c a * D a = 0) :
    |∑ a, c a * T a| ≤ (m : ℝ) ^ 4 * ε := by
  have heq : (∑ a, c a * T a) = ∑ a, c a * (T a - D a) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hcenter, sub_zero]
  rw [heq]
  calc
    _ ≤ ∑ a, |c a * (T a - D a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4 → Fin m, ε := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hc a) (abs_nonneg _)).trans
        (by simpa using hε a)
    _ = (m : ℝ) ^ 4 * ε := by simp [Fintype.card_fun]

/-- F has four choices at each of four positions, hence 256 patterns. -/
theorem f_pattern_error_bound (c T D : (Fin 4 → Fin 4) → ℝ) (ε : ℝ)
    (hc : ∀ a, |c a| ≤ 1) (hε : ∀ a, |T a - D a| ≤ ε)
    (hcenter : ∑ a, c a * D a = 0) :
    |∑ a, c a * T a| ≤ 256 * ε := by
  have h := fourCycle_error_bound 4 c T D ε hc hε hcenter
  norm_num at h ⊢
  exact h

/-- G has two choices at each of four positions, hence 16 patterns. -/
theorem g_pattern_error_bound (c T D : (Fin 4 → Fin 2) → ℝ) (ε : ℝ)
    (hc : ∀ a, |c a| ≤ 1) (hε : ∀ a, |T a - D a| ≤ ε)
    (hcenter : ∑ a, c a * D a = 0) :
    |∑ a, c a * T a| ≤ 16 * ε := by
  have h := fourCycle_error_bound 2 c T D ε hc hε hcenter
  norm_num at h ⊢
  exact h

/-- Four independent orderings of the residual positions. -/
abbrev ResidualOrders (r : ℕ) := Fin 4 → Equiv.Perm (Fin (r - 1))

theorem card_residualOrders (r : ℕ) :
    Fintype.card (ResidualOrders r) = (Nat.factorial (r - 1)) ^ 4 := by
  simp [ResidualOrders, Fintype.card_fun, Fintype.card_perm]

/-- Summing a function independent of the residual order gives the required
fourth power of the factorial. Identification with vertex tuples is separate. -/
theorem sum_residualOrders {S : Type*} [Fintype S] (r : ℕ) (f : S → ℝ) :
    (∑ s, ∑ _o : ResidualOrders r, f s) =
      (Nat.factorial (r - 1) : ℝ) ^ 4 * ∑ s, f s := by
  simp only [sum_const, card_univ, card_residualOrders, nsmul_eq_mul, Nat.cast_pow]
  rw [mul_sum]


/-- Coefficients and monomials of the four presence-edge choices for F. -/
def fChoiceCoeff (p : ℝ) : Fin 4 → ℝ := ![2 * p - p ^ 2, -1, -1, 1]
def fChoiceMonomial (x y : ℝ) : Fin 4 → ℝ := ![1, x, y, x * y]

theorem fChoice_expansion (p x y : ℝ) :
    fFactor p x y = ∑ j, fChoiceCoeff p j * fChoiceMonomial x y j := by
  simp [fChoiceCoeff, fChoiceMonomial, Fin.sum_univ_succ, fFactor]
  ring

theorem fChoiceCoeff_abs_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin 4) : |fChoiceCoeff p j| ≤ 1 := by
  fin_cases j <;> simp [fChoiceCoeff]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (1 - p), mul_nonneg hp (sub_nonneg.mpr hp1)]

/-- Product-to-sum conversion; the 256 choices are actual F monomials. -/
theorem f_fourCycle_expansion (p : ℝ) (x y : Fin 4 → ℝ) :
    (∏ i, fFactor p (x i) (y i)) =
      ∑ a : Fin 4 → Fin 4,
        (∏ i, fChoiceCoeff p (a i)) *
          ∏ i, fChoiceMonomial (x i) (y i) (a i) := by
  simp_rw [fChoice_expansion]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  exact prod_mul_distrib

/-- Cancellation of the full F density sum, including the input-edge density. -/
theorem f_choice_density_sum (p : ℝ) :
    (∑ a : Fin 4 → Fin 4, (∏ i, fChoiceCoeff p (a i)) *
      (p ^ 4 * ∏ i, fChoiceMonomial p p (a i))) = 0 := by
  have h := f_fourCycle_expansion p (fun _ => p) (fun _ => p)
  simp only [fFactor_density, prod_const, card_univ, Fintype.card_fin,
    zero_pow (by decide : 4 ≠ 0)] at h
  calc
    _ = p ^ 4 * ∑ a : Fin 4 → Fin 4,
        (∏ i, fChoiceCoeff p (a i)) * ∏ i : Fin 4, fChoiceMonomial p p (a i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = 0 := by rw [← h, mul_zero]

/-- F concentration input is a bound on each of the 256 monomial averages. -/
theorem f_centered_average_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (T : (Fin 4 → Fin 4) → ℝ) (ε : ℝ)
    (hε : ∀ a, |T a - p ^ 4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε) :
    |∑ a, (∏ i, fChoiceCoeff p (a i)) * T a| ≤ 256 * ε := by
  apply f_pattern_error_bound _ T _ ε _ hε (f_choice_density_sum p)
  intro a
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => fChoiceCoeff_abs_le hp hp1 (a i))


def gChoiceCoeff (p : ℝ) : Fin 2 → ℝ := ![-p, 1]
def gChoiceMonomial (x : ℝ) : Fin 2 → ℝ := ![1, x]

theorem gChoice_expansion (p x : ℝ) :
    x - p = ∑ j, gChoiceCoeff p j * gChoiceMonomial x j := by
  simp [gChoiceCoeff, gChoiceMonomial, Fin.sum_univ_succ]
  ring

theorem g_fourCycle_expansion (p : ℝ) (x : Fin 4 → ℝ) :
    (∏ i, (x i - p)) =
      ∑ a : Fin 4 → Fin 2, (∏ i, gChoiceCoeff p (a i)) *
        ∏ i, gChoiceMonomial (x i) (a i) := by
  simp_rw [gChoice_expansion]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  exact prod_mul_distrib

theorem g_choice_density_sum (p : ℝ) :
    (∑ a : Fin 4 → Fin 2, (∏ i, gChoiceCoeff p (a i)) *
      (p ^ 4 * ∏ i, gChoiceMonomial p (a i))) = 0 := by
  have h := g_fourCycle_expansion p (fun _ => p)
  simp only [sub_self, prod_const, card_univ, Fintype.card_fin,
    zero_pow (by decide : 4 ≠ 0)] at h
  calc
    _ = p ^ 4 * ∑ a : Fin 4 → Fin 2,
        (∏ i, gChoiceCoeff p (a i)) * ∏ i : Fin 4, gChoiceMonomial p (a i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = 0 := by rw [← h, mul_zero]

theorem g_centered_average_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (T : (Fin 4 → Fin 2) → ℝ) (ε : ℝ)
    (hε : ∀ a, |T a - p ^ 4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε) :
    |∑ a, (∏ i, gChoiceCoeff p (a i)) * T a| ≤ 16 * ε := by
  apply g_pattern_error_bound _ T _ ε _ hε (g_choice_density_sum p)
  intro a
  rw [abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  have hj : ∀ j, |gChoiceCoeff p j| ≤ 1 := by
    intro j
    fin_cases j <;> simp [gChoiceCoeff, abs_of_nonneg hp, hp1]
  exact hj (a i)


/-- Finite weighted averaging commutes with a choice expansion. No positivity
or normalization of the weights is needed for this identity. -/
theorem weighted_choice_expansion {I A : Type*} [Fintype I] [Fintype A]
    (w z : I → ℝ) (c : A → ℝ) (M : I → A → ℝ)
    (hz : ∀ i, z i = ∑ a, c a * M i a) :
    (∑ i, w i * z i) = ∑ a, c a * ∑ i, w i * M i a := by
  simp_rw [hz, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

/-- A pointwise F concentration input, suitable for weights supported on
root-avoiding injections. The four input indicators are included in `w`. -/
theorem f_weighted_average_bound {I : Type*} [Fintype I]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (w : I → ℝ)
    (x y : I → Fin 4 → ℝ) (ε : ℝ)
    (hε : ∀ a : Fin 4 → Fin 4,
      |(∑ t, w t * ∏ i, fChoiceMonomial (x t i) (y t i) (a i)) -
        p ^ 4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε) :
    |∑ t, w t * ∏ i, fFactor p (x t i) (y t i)| ≤ 256 * ε := by
  rw [weighted_choice_expansion w _ _ _ (fun t => f_fourCycle_expansion p (x t) (y t))]
  exact f_centered_average_bound hp hp1 _ ε hε

theorem g_weighted_average_bound {I : Type*} [Fintype I]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (w : I → ℝ)
    (x : I → Fin 4 → ℝ) (ε : ℝ)
    (hε : ∀ a : Fin 4 → Fin 2,
      |(∑ t, w t * ∏ i, gChoiceMonomial (x t i) (a i)) -
        p ^ 4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε) :
    |∑ t, w t * ∏ i, (x t i - p)| ≤ 16 * ε := by
  rw [weighted_choice_expansion w _ _ _ (fun t => g_fourCycle_expansion p (x t))]
  exact g_centered_average_bound hp hp1 _ ε hε

/-- Reuse the collision count to pass from any bound on the injective sum
to a normalized full tuple sum. The denominator can later be specialized
using `fact_pow_N_eq` and `collision_normalized`. -/
theorem normalized_tuple_bound (r n : ℕ) (roots : Finset (Fin n))
    (f : (Fin (4 * r) → Fin n) → ℝ) {B D : ℝ}
    (hD : 0 ≤ D) (hf : ∀ x, |f x| ≤ 1)
    (hgood : |∑ x ∈ univ.filter (Good roots), f x| ≤ B) :
    |(∑ x, f x) / D| ≤
      (B + (((4 * r).choose 2 + 4 * r * roots.card : ℕ) : ℝ) *
        (n : ℝ) ^ (4 * r - 1)) / D := by
  rw [abs_div, abs_of_nonneg hD, sum_eq_good_add_bad roots f]
  apply div_le_div_of_nonneg_right _ hD
  apply (abs_add_le _ _).trans
  apply add_le_add hgood
  simpa using abs_sum_bad_fourR r n roots f (by norm_num : (0 : ℝ) ≤ 1) hf


/-- A cycle of seats with an enumeration of every residual vertex set. -/
abbrev OrderedResidualCycle {S V : Type*} (r : ℕ) (A : S → Finset V) :=
  Σ s : Fin 4 → S, ∀ i : Fin 4, Fin (r - 1) ≃ A (s i)

/-- Each cycle has exactly ((r-1)!)^4 residual enumerations. -/
theorem card_residual_enumerations {S V : Type*} [DecidableEq V]
    (r : ℕ) (A : S → Finset V) (hA : ∀ s, (A s).card = r - 1)
    (s : Fin 4 → S) :
    Fintype.card (∀ i : Fin 4, Fin (r - 1) ≃ A (s i)) =
      (Nat.factorial (r - 1)) ^ 4 := by
  classical
  rw [Fintype.card_pi]
  have hc : ∀ i : Fin 4, Fintype.card (Fin (r - 1) ≃ A (s i)) =
      Nat.factorial (r - 1) := by
    intro i
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hA])), Fintype.card_fin]
  simp [hc]

/-- Conversion from residual-enumerated cycles to seat cycles. This proves
multiplicity for actual residual sets, without choosing a preferred ordering. -/
theorem sum_orderedResidualCycle {S V : Type*} [Fintype S] [DecidableEq V]
    (r : ℕ) (A : S → Finset V) (hA : ∀ s, (A s).card = r - 1)
    (f : (Fin 4 → S) → ℝ) :
    (∑ t : OrderedResidualCycle r A, f t.1) =
      (Nat.factorial (r - 1) : ℝ) ^ 4 * ∑ s, f s := by
  classical
  rw [Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro s _
  dsimp only
  rw [sum_const, card_univ, card_residual_enumerations r A hA,
    nsmul_eq_mul, Nat.cast_pow]


/-- Conditional finite interior bound. The injective-sum estimate is supplied
by the centered pattern average; all collision and normalization factors are
proved here. -/
theorem interior_tuple_bound (r n : ℕ) (hr : 1 ≤ r) (hn : 0 < n)
    (roots : Finset (Fin n)) {q N p E : ℝ} (hq : 0 < q)
    (hN : N = n * q)
    (hp : p = (Nat.factorial (r - 1) : ℝ) * q / (n : ℝ) ^ (r - 1))
    (hE : 0 ≤ E) (f : (Fin (4 * r) → Fin n) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    (hgood : |∑ x ∈ univ.filter (Good roots), f x| ≤
      ((n - roots.card).descFactorial (4 * r) : ℝ) * E) :
    |(∑ x, f x) / ((Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4)| ≤
      (p ^ 4)⁻¹ * E +
        (((4 * r).choose 2 + 4 * r * roots.card : ℕ) : ℝ) / ((n : ℝ) * p ^ 4) := by
  have hb := normalized_tuple_bound r n roots f
    (D := (Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4) (by positivity) hf hgood
  rw [add_div, mul_div_right_comm] at hb
  have hc := (injective_coeff_bound r n hr hn roots hq hN hp).1
  have hc' : ((n - roots.card).descFactorial (4 * r) : ℝ) /
      ((Nat.factorial (r - 1) : ℝ) ^ 4 * N ^ 4) ≤ (p ^ 4)⁻¹ := by linarith
  rw [collision_normalized r hr (by positivity) hq.ne' hN hp] at hb
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc' hE) _)

end RHM.Parts.P23S2
