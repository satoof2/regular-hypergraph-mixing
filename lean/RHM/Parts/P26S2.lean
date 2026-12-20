import RHM.Seats
import RHM.Parts.P25S1
import RHM.MatrixBounds
import RHM.Parts.P26S1
import RHM.Parts.SeatGapBounds
import Mathlib.Tactic.IntervalCases

/-!
# RHM-26-2：二ブロック共有の半分配と例外の合計（式 `shared` の有限版）

main.tex（7f61b43）L385-397、節「The signed contribution of a shared block」。

* 半分配：順序付き二手の組 `x` が共有するブロックの集合 `sh x` が一つまたは二つの
  とき、二つの場合だけ各ブロックに重み 1/2 を与えると元の和を厳密に一回復元する
  （`sum_eq_sum_blocks_shareWeight`）。
* 双線形誤差：ブロック内の順序付き異なる二席 `(a,a')` の係数行列が
  `p·𝟙 + G + X` で、`G`（中心化）と `X`（例外）のノルムが変数 `γ`, `e` で抑えられる
  とき、各ブロックの異なる二席を先に総和し（26-1 の `sum_blocks_offDiag_mul_eq`）
  `|M − p Σ_B (Σ_{a∈B} z_a)² + p Σ_a z_a²| ≤ (γ+e)(r−1) Σ_a ‖u_a‖²` を示す
  （`shared_abs_le`）。`μ` 平均版は `shared_avg_abs_le`。
* 下界：`p ≥ 0` でブロック平方を捨て `M ≥ −p Z₀ − 誤差`（`shared_avg_lower`）。
* 単位換算：14 の展開式（定数 `K` を変数）と合わせ `uZ − c ≤ E`
  （`gap_unit_of_expand_shared`）、さらに `RHM.gap_lower_of_seat_shared` に代入した形
  （`gap_lower_of_expand_seat_shared`）。

ノルムは `RHM.MatrixBounds.NormBound`（数え上げ内積）で表す。実際の配置上の
`matchingM_shared` は23の G ノルム評価だけを入力とし、半分配・hreg・非例外一致・
例外行数2r²qと列数nqを証明する。`matchingM_mean_lower` で平均し、
`gap_lower_of_matching` は14の展開と25の席下界を引数として接続する。
-/

namespace RHM.Parts.P26S2

open Finset RHM.MatrixBounds

noncomputable section

/-! ### 半分配 -/

/-- 共有ブロック数 `k` に対する重み：`k = 2` のときだけ 1/2。 -/
def shareWeight (k : ℕ) : ℝ := if k = 2 then 1 / 2 else 1

theorem card_mul_shareWeight {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 2) :
    (k : ℝ) * shareWeight k = 1 := by
  interval_cases k <;> norm_num [shareWeight]

/-- 半分配で元の和を厳密に一回復元する。`P` は順序付き二手の組、`sh x` はその組が
共有するブロック集合（一つまたは二つ）。 -/
theorem sum_eq_sum_blocks_shareWeight {π β : Type*} [DecidableEq β]
    (P : Finset π) (blocks : Finset β) (sh : π → Finset β)
    (hsub : ∀ x ∈ P, sh x ⊆ blocks)
    (h1 : ∀ x ∈ P, 1 ≤ (sh x).card) (h2 : ∀ x ∈ P, (sh x).card ≤ 2) (F : π → ℝ) :
    ∑ x ∈ P, F x =
      ∑ B ∈ blocks, ∑ x ∈ P with B ∈ sh x, shareWeight (sh x).card * F x := by
  have hc : ∀ x ∈ P, F x = ∑ _B ∈ sh x, shareWeight (sh x).card * F x := by
    intro x hx
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_mul_shareWeight (h1 x hx) (h2 x hx),
      one_mul]
  rw [sum_congr rfl hc]
  refine sum_comm' fun x B => ?_
  constructor
  · rintro ⟨hx, hB⟩
    exact ⟨mem_filter.2 ⟨hx, hB⟩, hsub x hx hB⟩
  · rintro ⟨hx, -⟩
    exact ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

/-! ### 実際の配置上の失敗対と半分配 -/

section Configuration

open RHM.Seats RHM.P12S1 RHM.P12S2
open Classical

variable {n q k r : ℕ}

/-- 原稿の M の一状態の被積分量。平均は既存の `RHM.Seats.M` を使う。 -/
def matchingM (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r) : ℝ :=
  ∑ t : SeatPair (k := k) (r := r), ∑ s : SeatPair (k := k) (r := r),
    if badPair x t s then gradient f t x * gradient f s x else 0

theorem mean_matchingM (f : RHM.State n r q → ℝ) :
    RHM.mean (matchingM (k := k) f) = RHM.Seats.M (k := k) f := rfl

/-- 順序付きの二手で、共有ブロック上で同時交換が失敗するもの。 -/
def matchingPairs (x : SimpleArr n q k r) :
    Finset (SeatPair (k := k) (r := r) × SeatPair (k := k) (r := r)) :=
  univ.filter fun ts => badPair x ts.1 ts.2

def sharedBlocks (ts : SeatPair (k := k) (r := r) × SeatPair (k := k) (r := r)) :=
  blocks ts.1 ∩ blocks ts.2

theorem blocks_card_le_two (t : SeatPair (k := k) (r := r)) :
    (blocks t).card ≤ 2 := by
  induction t using Sym2.ind with
  | h a b =>
    apply (card_image_le).trans
    change ({a, b} : Finset _).card ≤ 2
    rcases (card_pair_eq_one_or_two (a := a) (b := b)) with h | h <;> omega

theorem matchingM_eq_sum (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r) :
    matchingM f x = ∑ ts ∈ matchingPairs x, gradient f ts.1 x * gradient f ts.2 x := by
  simp [matchingM, matchingPairs, sum_filter, Fintype.sum_prod_type]

/-- 実際の失敗対は共有一ブロックまたは二ブロックへ厳密に半分配できる。 -/
theorem matchingM_eq_alloc (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r) :
    matchingM f x = ∑ B : Fin k,
      ∑ ts ∈ matchingPairs x with B ∈ sharedBlocks ts,
        shareWeight (sharedBlocks ts).card * (gradient f ts.1 x * gradient f ts.2 x) := by
  rw [matchingM_eq_sum]
  apply sum_eq_sum_blocks_shareWeight
  · intros; exact subset_univ _
  · intro ts hts
    have h := (mem_filter.mp hts).2
    apply one_le_card.mpr
    exact not_disjoint_iff_nonempty_inter.mp h.2.2.2.1
  · intro ts _
    exact (card_le_card inter_subset_left).trans (blocks_card_le_two ts.1)

/-- ブロック B 側を第一席とする active 交換の向きは一意。 -/
theorem oriented_pair_injective (x : SimpleArr n q k r) (B : Fin k)
    {a b c d : Seat k r} (ha : a.1 = B) (hc : c.1 = B)
    (ht : Active s(a,b) x) (he : s(a,b) = s(c,d)) : a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp he with h | h
  · exact h
  · exfalso
    exact active_blocks x a b ht (ha.trans (hc.symm.trans (congrArg Prod.fst h.2.symm)))

/-- 共有ブロックに触れる交換は、そのブロック側を第一席に向けられる。 -/
theorem exists_oriented_pair (B : Fin k) (t : SeatPair (k := k) (r := r))
    (h : B ∈ blocks t) : ∃ a b : Seat k r, a.1 = B ∧ s(a,b) = t := by
  induction t using Sym2.ind with
  | h a b =>
    change B ∈ ({a,b} : Finset _).image Prod.fst at h
    simp only [mem_image, mem_insert, mem_singleton] at h
    obtain ⟨c, hc, he⟩ := h
    rcases hc with hc | hc
    · subst c; exact ⟨a,b,he,rfl⟩
    · subst c; exact ⟨b,a,he,Sym2.eq_swap⟩

end Configuration

/-! ### 順序付き異なる二席の和 -/

section OffDiag

variable {σ : Type*} [DecidableEq σ]

theorem sum_offDiag_eq_sum_erase (s : Finset σ) (f : σ → σ → ℝ) :
    ∑ q ∈ s.offDiag, f q.1 q.2 = ∑ a ∈ s, ∑ a' ∈ s.erase a, f a a' := by
  rw [offDiag, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← filter_ne' s a, sum_filter]
  refine sum_congr rfl fun a' _ => ?_
  by_cases h : a = a' <;> simp [h, eq_comm]

/-- 順序付き異なる二席の端点値の和：`Σ_{a≠a'} (x_a + x_{a'}) = 2(card−1) Σ_a x_a`。 -/
theorem sum_offDiag_add (s : Finset σ) (x : σ → ℝ) :
    ∑ q ∈ s.offDiag, (x q.1 + x q.2) = 2 * (((s.card : ℝ) - 1) * ∑ a ∈ s, x a) := by
  rw [sum_offDiag_eq_sum_erase s (fun a a' => x a + x a')]
  have h : ∀ a ∈ s, ∑ a' ∈ s.erase a, (x a + x a') =
      ((s.card : ℝ) - 1) * x a + ((∑ b ∈ s, x b) - x a) := by
    intro a ha
    rw [sum_add_distrib, sum_const, card_erase_of_mem ha, nsmul_eq_mul,
      sum_erase_eq_sub ha, Nat.cast_sub (one_le_card.2 ⟨a, ha⟩), Nat.cast_one]
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul]
  ring

/-- 各席は順序付き相手を `card − 1` 個持つ：`Σ_{a≠a'} (x_a + x_{a'})/2 = (card−1) Σ_a x_a`。 -/
theorem sum_offDiag_half (s : Finset σ) (x : σ → ℝ) :
    ∑ q ∈ s.offDiag, (x q.1 + x q.2) / 2 = ((s.card : ℝ) - 1) * ∑ a ∈ s, x a := by
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_offDiag_add]
  ring

end OffDiag

/-! ### 双線形形式の線形性 -/

section Bilin

variable {κ : Type*} [Fintype κ]

/-- 全成分 1 の行列。 -/
def ones : Matrix κ κ ℝ := fun _ _ => 1

theorem bilin_ones (v w : κ → ℝ) : bilin ones v w = (∑ b, v b) * (∑ c, w c) := by
  simp only [bilin, ones, mul_one]
  rw [sum_mul_sum]

theorem bilin_add (M M' : Matrix κ κ ℝ) (v w : κ → ℝ) :
    bilin (M + M') v w = bilin M v w + bilin M' v w := by
  simp only [bilin, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]

theorem bilin_smul (c : ℝ) (M : Matrix κ κ ℝ) (v w : κ → ℝ) :
    bilin (c • M) v w = c * bilin M v w := by
  simp only [bilin, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- 一組の席 `(a,a')`：係数 `p·𝟙 + G + X` の双線形形式と主項 `p z_a z_{a'}` の差を
`(γ+e)(‖u_a‖²+‖u_{a'}‖²)/2` で抑える（原稿の `‖G^R‖(‖u_a‖²+‖u_{a'}‖²)/2` と例外）。 -/
theorem pair_abs_le {p γ e : ℝ} {G X : Matrix κ κ ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e)
    (hG : NormBound G γ) (hX : NormBound X e) (v w : κ → ℝ) :
    |bilin (p • ones + G + X) v w - p * ((∑ b, v b) * (∑ c, w c))| ≤
      (γ + e) * (csq v + csq w) / 2 := by
  have hsplit : bilin (p • ones + G + X) v w - p * ((∑ b, v b) * (∑ c, w c)) =
      bilin (G + X) v w := by
    rw [add_assoc, bilin_add, bilin_smul, bilin_ones]; ring
  rw [hsplit]
  exact (hG.add hX).bilin_le_half (add_nonneg hγ he) v w

end Bilin

/-! ### 一状態での `shared` -/

section Shared

variable {σ κ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq β]

/-- ブロック `B` の席。 -/
def seatsOf (blk : σ → β) (B : β) : Finset σ := univ.filter fun a => blk a = B

/-- ブロックごとの順序付き異なる二席の双線形和（半分配後の `M` の形）。 -/
def sharedSum (blocks : Finset β) (blk : σ → β) (C : σ → σ → Matrix κ κ ℝ)
    (u : σ → κ → ℝ) : ℝ :=
  ∑ B ∈ blocks, ∑ q ∈ (seatsOf blk B).offDiag, bilin (C q.1 q.2) (u q.1) (u q.2)

/-- 式 `shared` の一状態版。席 `σ` はブロック `blk a ∈ blocks` に分割され、各ブロックは
`r` 席。同じブロックの異なる二席の係数行列は `p·𝟙 + G a a' + X a a'` で、
`‖G a a'‖ ≤ γ`、`‖X a a'‖ ≤ e`。`z_a = Σ_b u_a(b)`。 -/
theorem shared_abs_le (blocks : Finset β) (blk : σ → β) (hblk : ∀ a, blk a ∈ blocks)
    (r : ℕ) (hr : ∀ B ∈ blocks, (seatsOf blk B).card = r)
    (C G X : σ → σ → Matrix κ κ ℝ) (p γ e : ℝ) (hγ : 0 ≤ γ) (he : 0 ≤ e)
    (hC : ∀ a a', blk a = blk a' → a ≠ a' → C a a' = p • ones + G a a' + X a a')
    (hG : ∀ a a', blk a = blk a' → a ≠ a' → NormBound (G a a') γ)
    (hX : ∀ a a', blk a = blk a' → a ≠ a' → NormBound (X a a') e)
    (u : σ → κ → ℝ) :
    |sharedSum blocks blk C u -
        p * ((∑ B ∈ blocks, (∑ a ∈ seatsOf blk B, ∑ b, u a b) ^ 2) -
          ∑ a, (∑ b, u a b) ^ 2)| ≤
      (γ + e) * ((r : ℝ) - 1) * ∑ a, csq (u a) := by
  set z : σ → ℝ := fun a => ∑ b, u a b with hz
  -- 対角和を Z₀ の被積分量に同定する（ブロックは席の分割）
  have hdiag : ∑ B ∈ blocks, ∑ a ∈ seatsOf blk B, z a ^ 2 = ∑ a, z a ^ 2 := by
    simpa [seatsOf] using
      (sum_fiberwise_of_maps_to (s := univ) (t := blocks) (g := blk)
        (fun a _ => hblk a) (fun a => z a ^ 2))
  have hmain : p * ((∑ B ∈ blocks, (∑ a ∈ seatsOf blk B, z a) ^ 2) - ∑ a, z a ^ 2) =
      ∑ B ∈ blocks, ∑ q ∈ (seatsOf blk B).offDiag, p * (z q.1 * z q.2) := by
    rw [← hdiag, ← P26S1.sum_blocks_offDiag_mul_eq, mul_sum]
    exact sum_congr rfl fun B _ => by rw [mul_sum]
  have hmem : ∀ B, ∀ q ∈ (seatsOf blk B).offDiag, blk q.1 = blk q.2 ∧ q.1 ≠ q.2 := by
    intro B q hq
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
    simp only [seatsOf, mem_filter, mem_univ, true_and] at h1 h2
    exact ⟨h1.trans h2.symm, h3⟩
  change |sharedSum blocks blk C u - p * ((∑ B ∈ blocks, (∑ a ∈ seatsOf blk B, z a) ^ 2) -
    ∑ a, z a ^ 2)| ≤ _
  rw [hmain, sharedSum, ← sum_sub_distrib]
  calc |∑ B ∈ blocks, (∑ q ∈ (seatsOf blk B).offDiag, bilin (C q.1 q.2) (u q.1) (u q.2) -
          ∑ q ∈ (seatsOf blk B).offDiag, p * (z q.1 * z q.2))|
      ≤ ∑ B ∈ blocks, ∑ q ∈ (seatsOf blk B).offDiag,
          (γ + e) * (csq (u q.1) + csq (u q.2)) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => ?_)
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
        obtain ⟨hb, hne⟩ := hmem B q hq
        rw [hC _ _ hb hne]
        exact pair_abs_le hγ he (hG _ _ hb hne) (hX _ _ hb hne) _ _
    _ = ∑ B ∈ blocks, (γ + e) * (((r : ℝ) - 1) * ∑ a ∈ seatsOf blk B, csq (u a)) := by
        refine sum_congr rfl fun B hB => ?_
        rw [← hr B hB, ← sum_offDiag_half, mul_sum]
        exact sum_congr rfl fun q _ => by ring
    _ = (γ + e) * ((r : ℝ) - 1) * ∑ a, csq (u a) := by
        rw [← mul_sum, ← mul_sum, mul_assoc]
        congr 2
        simpa [seatsOf] using
          (sum_fiberwise_of_maps_to (s := univ) (t := blocks) (g := blk)
            (fun a _ => hblk a) (fun a => csq (u a)))

/-- 半分配と合成した一状態版：元の和 `Σ_{x∈P} F x` が、ブロックごとの重み付き和として
`sharedSum` の各ブロック項に一致するなら、同じ評価が元の和に成り立つ。 -/
theorem shared_abs_le_of_alloc {π : Type*} (P : Finset π) (sh : π → Finset β) (F : π → ℝ)
    (blocks : Finset β) (blk : σ → β) (hblk : ∀ a, blk a ∈ blocks)
    (hsub : ∀ x ∈ P, sh x ⊆ blocks)
    (h1 : ∀ x ∈ P, 1 ≤ (sh x).card) (h2 : ∀ x ∈ P, (sh x).card ≤ 2)
    (C G X : σ → σ → Matrix κ κ ℝ) (u : σ → κ → ℝ)
    (hreg : ∀ B ∈ blocks, ∑ x ∈ P with B ∈ sh x, shareWeight (sh x).card * F x =
      ∑ q ∈ (seatsOf blk B).offDiag, bilin (C q.1 q.2) (u q.1) (u q.2))
    (r : ℕ) (hr : ∀ B ∈ blocks, (seatsOf blk B).card = r)
    (p γ e : ℝ) (hγ : 0 ≤ γ) (he : 0 ≤ e)
    (hC : ∀ a a', blk a = blk a' → a ≠ a' → C a a' = p • ones + G a a' + X a a')
    (hG : ∀ a a', blk a = blk a' → a ≠ a' → NormBound (G a a') γ)
    (hX : ∀ a a', blk a = blk a' → a ≠ a' → NormBound (X a a') e) :
    |∑ x ∈ P, F x -
        p * ((∑ B ∈ blocks, (∑ a ∈ seatsOf blk B, ∑ b, u a b) ^ 2) -
          ∑ a, (∑ b, u a b) ^ 2)| ≤
      (γ + e) * ((r : ℝ) - 1) * ∑ a, csq (u a) := by
  have hM : ∑ x ∈ P, F x = sharedSum blocks blk C u := by
    rw [sum_eq_sum_blocks_shareWeight P blocks sh hsub h1 h2 F, sharedSum]
    exact sum_congr rfl hreg
  rw [hM]
  exact shared_abs_le blocks blk hblk r hr C G X p γ e hγ he hC hG hX u

open Classical in
/-- 例外支持の行・列計数から既存の shared 評価へ直接渡す有限版。
支持数自体と中心化行列の評価は入力であり、ノルム評価を追加仮定にしない。 -/
theorem shared_abs_le_of_exception_counts
    (blocks : Finset β) (blk : σ → β) (hblk : ∀ a, blk a ∈ blocks)
    (r : ℕ) (hr : ∀ B ∈ blocks, (seatsOf blk B).card = r)
    (C G X : σ → σ → Matrix κ κ ℝ) (p γ A B : ℝ)
    (hγ : 0 ≤ γ)
    (hC : ∀ a a', blk a = blk a' → a ≠ a' → C a a' = p • ones + G a a' + X a a')
    (hG : ∀ a a', blk a = blk a' → a ≠ a' → NormBound (G a a') γ)
    (hentry : ∀ a a', blk a = blk a' → a ≠ a' → ∀ b c, |X a a' b c| ≤ 1)
    (hrow : ∀ a a', blk a = blk a' → a ≠ a' → ∀ b,
      ((univ.filter fun c => X a a' b c ≠ 0).card : ℝ) ≤ A)
    (hcol : ∀ a a', blk a = blk a' → a ≠ a' → ∀ c,
      ((univ.filter fun b => X a a' b c ≠ 0).card : ℝ) ≤ B)
    (u : σ → κ → ℝ) :
    |sharedSum blocks blk C u -
        p * ((∑ D ∈ blocks, (∑ a ∈ seatsOf blk D, ∑ b, u a b) ^ 2) -
          ∑ a, (∑ b, u a b) ^ 2)| ≤
      (γ + Real.sqrt (A * B)) * ((r : ℝ) - 1) * ∑ a, csq (u a) := by
  classical
  apply shared_abs_le blocks blk hblk r hr C G X p γ (Real.sqrt (A * B))
    hγ (Real.sqrt_nonneg _) hC hG
  intro a a' hb hn
  simpa using schur_count (X a a') (by norm_num : (0 : ℝ) ≤ 1)
    (hentry a a' hb hn) (hrow a a' hb hn) (hcol a a' hb hn)

end Shared

section Regroup
open RHM.Seats RHM.P12S1 RHM.P12S2 Classical
variable {n q k r : ℕ}

/-- 実際の失敗判定と二ブロック共有の半分配を含む係数。 -/
def matchingCoeff (x : SimpleArr n q k r) (a a' b c : Seat k r) : ℝ :=
  if badPair x s(a,b) s(a',c) then
    shareWeight (sharedBlocks (s(a,b),s(a',c))).card else 0

/-- 固定ブロックでの席四つ組。先頭二席はブロック内の異なる席。 -/
def matchingTuples (x : SimpleArr n q k r) (B : Fin k) :=
  (((seatsOf (Prod.fst : Seat k r → Fin k) B).offDiag).product
    (univ : Finset (Seat k r × Seat k r))).filter
      (fun v => badPair x s(v.1.1,v.2.1) s(v.1.2,v.2.2))

theorem matching_hreg (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r) (B : Fin k) :
    (∑ ts ∈ matchingPairs x with B ∈ sharedBlocks ts,
      shareWeight (sharedBlocks ts).card * (gradient f ts.1 x * gradient f ts.2 x)) =
    ∑ aa ∈ (seatsOf (Prod.fst : Seat k r → Fin k) B).offDiag,
      bilin (matchingCoeff x aa.1 aa.2) (RHM.Seats.u f x aa.1) (RHM.Seats.u f x aa.2) := by
  let toPair := fun v : (Seat k r × Seat k r) × (Seat k r × Seat k r) =>
    (s(v.1.1,v.2.1), s(v.1.2,v.2.2))
  have hm v : v ∈ matchingTuples x B ↔
      v.1.1.1 = B ∧ v.1.2.1 = B ∧ v.1.1 ≠ v.1.2 ∧
        badPair x (toPair v).1 (toPair v).2 := by
    simp [matchingTuples, seatsOf, mem_offDiag, and_assoc, toPair]
  have hsum : (∑ v ∈ matchingTuples x B,
      shareWeight (sharedBlocks (toPair v)).card *
        (gradient f (toPair v).1 x * gradient f (toPair v).2 x)) =
      ∑ ts ∈ matchingPairs x with B ∈ sharedBlocks ts,
        shareWeight (sharedBlocks ts).card * (gradient f ts.1 x * gradient f ts.2 x) := by
    apply sum_bij (fun v _ => toPair v)
    · intro v hv
      obtain ⟨ha,hc,_,hh⟩ := (hm v).mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,?_⟩
      change B ∈ (endpoints s(v.1.1,v.2.1)).image Prod.fst ∩
        (endpoints s(v.1.2,v.2.2)).image Prod.fst
      apply mem_inter.mpr
      constructor
      · exact mem_image.mpr ⟨v.1.1, by simp [endpoints], ha⟩
      · exact mem_image.mpr ⟨v.1.2, by simp [endpoints], hc⟩
    · intro v hv w hw he
      obtain ⟨ha,hc,_,hh⟩ := (hm v).mp hv
      obtain ⟨hd,he',_,_⟩ := (hm w).mp hw
      have h1 := oriented_pair_injective x B ha hd hh.1 (congrArg Prod.fst he)
      have h2 := oriented_pair_injective x B hc he' hh.2.1 (congrArg Prod.snd he)
      exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2 h2.2)
    · intro ts hts
      have hh := (mem_filter.mp (mem_filter.mp hts).1).2
      have hb := (mem_filter.mp hts).2
      obtain ⟨a,b,ha,ht⟩ := exists_oriented_pair B ts.1 (mem_inter.mp hb).1
      obtain ⟨c,d,hc,hs⟩ := exists_oriented_pair B ts.2 (mem_inter.mp hb).2
      have hbad : badPair x s(a,b) s(c,d) := by rwa [ht,hs]
      have hne : a ≠ c := by
        intro he
        exact (disjoint_left.mp hbad.2.2.1) (show a ∈ endpoints s(a,b) by simp [endpoints]) (by simp [endpoints,he])
      exact ⟨((a,c),(b,d)), (hm _).mpr ⟨ha,hc,hne,hbad⟩, Prod.ext ht hs⟩
    · intros; rfl
  rw [← hsum]
  simp only [matchingTuples, sum_filter]
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro aa haa
  rw [Fintype.sum_prod_type]
  unfold bilin
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases hh : badPair x s(aa.1,b) s(aa.2,c)
  · simp [toPair, matchingCoeff, hh, RHM.Seats.u]; ring
  · simp [toPair, matchingCoeff, hh]

theorem matchingM_eq_sharedSum (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r) :
    matchingM f x = sharedSum univ Prod.fst (matchingCoeff x) (RHM.Seats.u f x) := by
  rw [matchingM_eq_alloc, sharedSum]
  exact sum_congr rfl fun B _ => matching_hreg f x B

theorem seatsOf_card (B : Fin k) :
    (seatsOf (Prod.fst : Seat k r → Fin k) B).card = r := by
  have h : seatsOf (Prod.fst : Seat k r → Fin k) B =
      ({B} : Finset (Fin k)).product (univ : Finset (Fin r)) := by
    ext ⟨i,j⟩
    simp [seatsOf, Finset.product_eq_sprod, eq_comm]
  rw [h, Finset.product_eq_sprod, card_product]
  simp

/-- 実際の M の shared 評価。hreg とブロック席数は証明済みであり入力不要。 -/
theorem matchingM_shared_abs_le (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (G X : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (p γ A D : ℝ) (hγ : 0 ≤ γ)
    (hC : ∀ a a', a.1 = a'.1 → a ≠ a' →
      matchingCoeff x a a' = p • ones + G a a' + X a a')
    (hG : ∀ a a', a.1 = a'.1 → a ≠ a' → NormBound (G a a') γ)
    (hentry : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ b c, |X a a' b c| ≤ 1)
    (hrow : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ b,
      ((univ.filter fun c => X a a' b c ≠ 0).card : ℝ) ≤ A)
    (hcol : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ c,
      ((univ.filter fun b => X a a' b c ≠ 0).card : ℝ) ≤ D) :
    |matchingM f x - p *
      ((∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a) ^ 2) -
        ∑ a, RHM.Seats.z f x a ^ 2)| ≤
      (γ + Real.sqrt (A * D)) * ((r : ℝ) - 1) * ∑ a, csq (RHM.Seats.u f x a) := by
  rw [matchingM_eq_sharedSum]
  exact shared_abs_le_of_exception_counts univ Prod.fst (fun _ => mem_univ _)
    r (fun B _ => seatsOf_card B) (matchingCoeff x) G X p γ A D hγ hC hG
    hentry hrow hcol (RHM.Seats.u f x)

/-- 半分配を含む実際の係数は [0,1] に入る。 -/
theorem matchingCoeff_bounds (x : SimpleArr n q k r) (a a' b c : Seat k r) :
    0 ≤ matchingCoeff x a a' b c ∧ matchingCoeff x a a' b c ≤ 1 := by
  unfold matchingCoeff shareWeight
  split_ifs <;> norm_num

/-- 占有係数 H と実際の係数との差を例外として定義すると成分評価は自動。 -/
def matchingException (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' : Seat k r) : Matrix (Seat k r) (Seat k r) ℝ :=
  fun b c => matchingCoeff x a a' b c - H a a' b c

theorem matchingException_entry (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (hH : ∀ a a' b c, 0 ≤ H a a' b c ∧ H a a' b c ≤ 1)
    (a a' b c : Seat k r) : |matchingException x H a a' b c| ≤ 1 := by
  have hc := matchingCoeff_bounds x a a' b c
  have hh := hH a a' b c
  change |matchingCoeff x a a' b c - H a a' b c| ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- 列支持数の上限は席の総数 kr。 -/
theorem matchingException_col (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' c : Seat k r) :
    ((univ.filter fun b => matchingException x H a a' b c ≠ 0).card : ℝ) ≤
      (k : ℝ) * r := by
  have h := card_filter_le (s := (univ : Finset (Seat k r)))
    (p := fun b => matchingException x H a a' b c ≠ 0)
  have hc : Fintype.card (Seat k r) = k * r := by simp [Seat]
  simpa [card_univ, hc, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr h

/-- 占有行列 H の中心化評価と例外の行計数を実際の M に接続。
成分評価・列計数・分解・hreg は入力から除去した。 -/
theorem matchingM_shared_of_occupancy (f : RHM.State n r q → ℝ)
    (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (p γ A : ℝ) (hγ : 0 ≤ γ)
    (hH : ∀ a a' b c, 0 ≤ H a a' b c ∧ H a a' b c ≤ 1)
    (hG : ∀ a a', a.1 = a'.1 → a ≠ a' → NormBound (H a a' - p • ones) γ)
    (hrow : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ b,
      ((univ.filter fun c => matchingException x H a a' b c ≠ 0).card : ℝ) ≤ A) :
    |matchingM f x - p *
      ((∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a) ^ 2) -
        ∑ a, RHM.Seats.z f x a ^ 2)| ≤
      (γ + Real.sqrt (A * ((k : ℝ) * r))) * ((r : ℝ) - 1) *
        ∑ a, csq (RHM.Seats.u f x a) := by
  apply matchingM_shared_abs_le f x (fun a a' => H a a' - p • ones)
    (matchingException x H) p γ A ((k : ℝ) * r) hγ
  · intro a a' _ _
    ext b c
    change matchingCoeff x a a' b c =
      p * 1 + (H a a' b c - p * 1) + (matchingCoeff x a a' b c - H a a' b c)
    ring
  · exact hG
  · intro a a' _ _ b c
    exact matchingException_entry x H hH a a' b c
  · exact hrow
  · intro a a' _ _ c
    exact matchingException_col x H a a' c

/-- inactive な行・列を占有係数で埋めた実際の係数。 -/
def completedCoeff (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' : Seat k r) : Matrix (Seat k r) (Seat k r) ℝ := fun b c =>
  if Active s(a,b) x ∧ Active s(a',c) x then matchingCoeff x a a' b c
  else H a a' b c

def activeException (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' : Seat k r) : Matrix (Seat k r) (Seat k r) ℝ := fun b c =>
  completedCoeff x H a a' b c - H a a' b c

theorem completedCoeff_bilin (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ) (a a' : Seat k r) :
    bilin (completedCoeff x H a a') (RHM.Seats.u f x a) (RHM.Seats.u f x a') =
    bilin (matchingCoeff x a a') (RHM.Seats.u f x a) (RHM.Seats.u f x a') := by
  unfold bilin
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases hb : Active s(a,b) x
  · by_cases hc : Active s(a',c) x
    · simp [completedCoeff,hb,hc]
    · simp [completedCoeff,hb,hc,RHM.Seats.u,gradient,grad]
  · simp [completedCoeff,hb,RHM.Seats.u,gradient,grad]

theorem matchingM_eq_completed (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ) :
    matchingM f x = sharedSum univ Prod.fst (completedCoeff x H) (RHM.Seats.u f x) := by
  rw [matchingM_eq_sharedSum]
  unfold sharedSum
  apply sum_congr rfl
  intro B _
  exact sum_congr rfl fun aa _ => (completedCoeff_bilin f x H aa.1 aa.2).symm

theorem activeException_entry (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (hH : ∀ a a' b c, 0 ≤ H a a' b c ∧ H a a' b c ≤ 1)
    (a a' b c : Seat k r) : |activeException x H a a' b c| ≤ 1 := by
  unfold activeException completedCoeff
  split_ifs
  · exact matchingException_entry x H hH a a' b c
  · simp

/-- 非零の例外は active な行・列だけにある。 -/
theorem activeException_support (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' b c : Seat k r) (h : activeException x H a a' b c ≠ 0) :
    Active s(a,b) x ∧ Active s(a',c) x := by
  by_contra hn
  exact h (by simp [activeException,completedCoeff,hn])

/-- 非例外での係数一致を用いた実際の幾何学的行計数。
例外集合の大きさは既存 touching_le から証明する。 -/
theorem activeException_row (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (a a' b : Seat k r)
    (hfar : ∀ c, Active s(a,b) x → Active s(a',c) x →
      Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1) →
      matchingCoeff x a a' b c = H a a' b c) :
    (univ.filter fun c => activeException x H a a' b c ≠ 0).card ≤ 2*r^2*q := by
  apply (card_le_card (show
    (univ.filter fun c => activeException x H a a' b c ≠ 0) ⊆
      P25S1.touching x (blockVerts x.val a.1 ∪ blockVerts x.val b.1) from ?_)).trans
  · apply (P25S1.touching_le x _).trans
    have h := card_union_le (blockVerts x.val a.1) (blockVerts x.val b.1)
    rw [card_blockVerts x.property, card_blockVerts x.property] at h
    calc
      _ ≤ (r+r)*(q*r) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  · intro c hc
    have hn := (mem_filter.mp hc).2
    obtain ⟨ha,hc'⟩ := activeException_support x H a a' b c hn
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro hd
    exact hn (by simp [activeException,completedCoeff,ha,hc',hfar c ha hc' hd])

/-- active 部分の非例外一致から、実際の M の shared 評価へ。
例外行数・列数・成分・inactive 部分の調整はすべて内部で処理する。 -/
theorem matchingM_shared_of_far (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (H : Seat k r → Seat k r → Matrix (Seat k r) (Seat k r) ℝ)
    (p γ : ℝ) (hγ : 0 ≤ γ)
    (hH : ∀ a a' b c, 0 ≤ H a a' b c ∧ H a a' b c ≤ 1)
    (hG : ∀ a a', a.1 = a'.1 → a ≠ a' → NormBound (H a a' - p • ones) γ)
    (hfar : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ b c,
      Active s(a,b) x → Active s(a',c) x →
      Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1) →
      matchingCoeff x a a' b c = H a a' b c) :
    |matchingM f x - p *
      ((∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a) ^ 2) -
        ∑ a, RHM.Seats.z f x a ^ 2)| ≤
      (γ + Real.sqrt ((2*(r:ℝ)^2*q) * ((n:ℝ)*q))) * ((r : ℝ) - 1) *
        ∑ a, csq (RHM.Seats.u f x a) := by
  rw [matchingM_eq_completed f x H]
  apply shared_abs_le_of_exception_counts univ Prod.fst (fun _ => mem_univ _)
    r (fun B _ => seatsOf_card B) (completedCoeff x H)
    (fun a a' => H a a' - p • ones) (activeException x H) p γ
    (2*(r:ℝ)^2*q) ((n:ℝ)*q) hγ
  · intro a a' _ _
    ext b c
    change completedCoeff x H a a' b c = p*1 + (H a a' b c - p*1) +
      (completedCoeff x H a a' b c - H a a' b c)
    ring
  · exact hG
  · intro a a' _ _ b c
    exact activeException_entry x H hH a a' b c
  · intro a a' he hn b
    exact_mod_cast activeException_row x H a a' b (hfar a a' he hn b)
  · intro a a' _ _ c
    have hc : (univ : Finset (Seat k r)).card = n*q := by
      rw [card_univ, ← Fintype.card_congr x.val]
      simp [Token]
    have h := (card_filter_le (univ : Finset (Seat k r))
      (fun b => activeException x H a a' b c ≠ 0)).trans hc.le
    exact_mod_cast h

/-- 同じブロックの二席を除いた原稿の R。 -/
def sharedResidual (x : SimpleArr n q k r) (a a' : Seat k r) :=
  ((blockVerts x.val a.1).erase (label x a)).erase (label x a')

/-- 原稿の具体的占有係数 X_{R+β+γ}。 -/
def sharedOccupancy (x : SimpleArr n q k r) (a a' : Seat k r) :
    Matrix (Seat k r) (Seat k r) ℝ := fun b c =>
  P23S1.ind2 (P25S1.edges x) (sharedResidual x a a') (label x b) (label x c)

theorem sharedOccupancy_bounds (x : SimpleArr n q k r) (a a' b c : Seat k r) :
    0 ≤ sharedOccupancy x a a' b c ∧ sharedOccupancy x a a' b c ≤ 1 := by
  unfold sharedOccupancy P23S1.ind2
  split_ifs <;> norm_num

theorem sharedOccupancy_centered (x : SimpleArr n q k r) (a a' : Seat k r) (p : ℝ) :
    sharedOccupancy x a a' - p • ones =
      P23S1.Gmat (P25S1.edges x) p (label x) (sharedResidual x a a') := by
  ext b c
  change P23S1.ind2 _ _ _ _ - p*1 = P23S1.ind2 _ _ _ _ - p
  ring

theorem sharedResidual_card (x : SimpleArr n q k r) (a a' : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') : (sharedResidual x a a').card = r-2 := by
  have hlabel : label x a ≠ label x a' := by
    intro h
    apply hn
    apply Prod.ext he
    apply x.property.1 a.1
    simpa only [label, ← he] using h
  have hmem : label x a' ∈ blockVerts x.val a.1 := by
    rw [he]
    exact P23S1.label_mem x a'
  rw [sharedResidual, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hlabel,hmem⟩),
    card_erase_of_mem (P23S1.label_mem x a), card_blockVerts x.property]
  omega

/-- 非例外の第三ブロックは両入力ブロックと異なる。 -/
theorem far_blocks (x : SimpleArr n q k r) (a b c : Seat k r)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  constructor
  · intro h
    exact disjoint_left.mp hd (mem_union_left _ (P23S1.label_mem x a))
      (h ▸ P23S1.label_mem x a)
  · intro h
    exact disjoint_left.mp hd (mem_union_right _ (P23S1.label_mem x b))
      (h ▸ P23S1.label_mem x b)

/-- 非例外では共有ブロックは一つだけ。二ブロック半分配は例外側に限られる。 -/
theorem far_sharedBlocks (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (ha : Active s(a,b) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    sharedBlocks (s(a,b),s(a',c)) = {a.1} := by
  have hab := active_blocks x a b ha
  obtain ⟨hac,hbc⟩ := far_blocks x a b c hd
  ext B
  change B ∈ ({a,b} : Finset _).image Prod.fst ∩
    ({a',c} : Finset _).image Prod.fst ↔ B ∈ ({a.1} : Finset _)
  simp only [mem_inter,mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨u,hu,huB⟩,⟨v,hv,hvB⟩⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huB.symm
    · exact huB.symm
    · exact False.elim (hab (he.trans (hvB.trans huB.symm)))
    · exact False.elim (hbc (huB.trans hvB.symm))
  · intro hB
    exact ⟨⟨a,Or.inl rfl,hB.symm⟩,⟨a',Or.inl rfl,he.symm.trans hB.symm⟩⟩

/-- 非例外では席も互いに素で、実際の係数は同時交換の非単純性の指示関数。 -/
theorem far_matchingCoeff (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a')
    (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    matchingCoeff x a a' b c =
      if ¬ IsSimple (swapArr s(a',c) (swapArr s(a,b) x.val)) then 1 else 0 := by
  have hab := active_blocks x a b ha
  obtain ⟨hac,hbc⟩ := far_blocks x a b c hd
  have hba : b ≠ a' := fun e => hab (he.trans (congrArg Prod.fst e).symm)
  have hac' : a ≠ c := fun e => hac (congrArg Prod.fst e)
  have hbc' : b ≠ c := fun e => hbc (congrArg Prod.fst e)
  have hs : Disjoint (endpoints s(a,b)) (endpoints s(a',c)) := by
    change Disjoint ({a,b} : Finset _) {a',c}
    simp [hn,hba,hac',hbc',disjoint_left]
  have hb : ¬ Disjoint (blocks s(a,b)) (blocks s(a',c)) := by
    rw [disjoint_iff_inter_eq_empty]
    change sharedBlocks (s(a,b),s(a',c)) ≠ ∅
    rw [far_sharedBlocks x a a' b c he ha hd]
    simp
  unfold matchingCoeff badPair
  rw [far_sharedBlocks x a a' b c he ha hd]
  simp [ha,hc,hs,hb,shareWeight]

/-- 非例外の具体的な係数一致に必要な残りの命題を、単純性の同値に絞る。 -/
theorem far_occupancy_of_simple_iff (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a')
    (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1))
    (hsimple : (¬ IsSimple (swapArr s(a',c) (swapArr s(a,b) x.val))) ↔
      label x b ∉ sharedResidual x a a' ∧ label x c ∉ sharedResidual x a a' ∧
      label x b ≠ label x c ∧
      insert (label x b) (insert (label x c) (sharedResidual x a a')) ∈ P25S1.edges x) :
    matchingCoeff x a a' b c = sharedOccupancy x a a' b c := by
  rw [far_matchingCoeff x a a' b c he hn ha hc hd]
  simp only [sharedOccupancy,P23S1.ind2,hsimple]

/-- 23 の全残余集合に対する G 評価を、具体的占有行列の shared 評価へ渡す。 -/
theorem matchingM_shared_of_G (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (p γ : ℝ) (hγ : 0 ≤ γ)
    (hG : ∀ R : Finset (Fin n), R.card = r-2 →
      NormBound (P23S1.Gmat (P25S1.edges x) p (label x) R) γ)
    (hfar : ∀ a a', a.1 = a'.1 → a ≠ a' → ∀ b c,
      Active s(a,b) x → Active s(a',c) x →
      Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1) →
      matchingCoeff x a a' b c = sharedOccupancy x a a' b c) :
    |matchingM f x - p *
      ((∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a) ^ 2) -
        ∑ a, RHM.Seats.z f x a ^ 2)| ≤
      (γ + Real.sqrt ((2*(r:ℝ)^2*q) * ((n:ℝ)*q))) * ((r : ℝ) - 1) *
        ∑ a, csq (RHM.Seats.u f x a) := by
  apply matchingM_shared_of_far f x (sharedOccupancy x) p γ hγ
    (sharedOccupancy_bounds x) _ hfar
  intro a a' he hn
  rw [sharedOccupancy_centered]
  exact hG _ (sharedResidual_card x a a' he hn)

/-- active・非例外条件のもとでは占有指示関数の重複除外は自動。 -/
theorem far_sharedOccupancy (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    sharedOccupancy x a a' b c =
      if insert (label x b) (insert (label x c) (sharedResidual x a a')) ∈ P25S1.edges x
      then 1 else 0 := by
  have hb : label x b ∉ sharedResidual x a a' := fun h =>
    active_out x a b ha (mem_of_mem_erase (mem_of_mem_erase h))
  have hcc : label x c ∉ sharedResidual x a a' := by
    intro h
    have hm := mem_of_mem_erase (mem_of_mem_erase h)
    change label x c ∈ blockVerts x.val a.1 at hm
    rw [he] at hm
    exact active_out x a' c hc hm
  have hbc : label x b ≠ label x c := by
    intro h
    exact disjoint_left.mp hd (mem_union_right _ (P23S1.label_mem x b))
      (h.symm ▸ P23S1.label_mem x c)
  simp [sharedOccupancy,P23S1.ind2,hb,hcc,hbc]

/-- 任意の配置での交換後の頂点。中間配置の単純性は不要。 -/
theorem swap_vertex_raw (y : Arr n q k r) (a b : Seat k r) (i : Fin k) (j : Fin r) :
    vertexAt (swapArr s(a,b) y) i j =
      vertexAt y (Equiv.swap a b (i,j)).1 (Equiv.swap a b (i,j)).2 := by
  simp [vertexAt,swapArr,seatSwap_mk]

/-- 二つ目の交換が触れないブロックは最初の交換の出力のまま。 -/
theorem double_swap_first_external (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (ha : Active s(a,b) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    blockVerts (swapArr s(a',c) (swapArr s(a,b) x.val)) b.1 =
      blockVerts (swapArr s(a,b) x.val) b.1 := by
  have hba : b.1 ≠ a'.1 := fun e => active_blocks x a b ha (he.trans e.symm)
  have hbc := (far_blocks x a b c hd).2
  apply image_congr
  intro j _
  rw [swap_vertex_raw]
  rw [Equiv.swap_apply_of_ne_of_ne
    (fun (h : (b.1,j) = a') => by have e := congrArg Prod.fst h; exact hba e)
    (fun (h : (b.1,j) = c) => by have e := congrArg Prod.fst h; exact hbc e)]

/-- c 側の出力も、元配置から二つ目を単独適用した出力と一致。 -/
theorem double_swap_second_external (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    blockVerts (swapArr s(a',c) (swapArr s(a,b) x.val)) c.1 =
      blockVerts (swapArr s(a',c) x.val) c.1 := by
  have hab := active_blocks x a b ha
  obtain ⟨hac,hbc⟩ := far_blocks x a b c hd
  have hab' : a' ≠ b := fun e => hab (he.trans (congrArg Prod.fst e))
  apply image_congr
  intro j _
  rw [swap_vertex_raw,swap_vertex_raw,swap_vertex_raw]
  by_cases hj : (c.1,j) = c
  · rw [hj,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (Ne.symm hn) hab']
  · rw [Equiv.swap_apply_of_ne_of_ne
      (fun (h : (c.1,j) = a') => hac (he.trans (congrArg Prod.fst h).symm)) hj]
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun (h : (c.1,j) = a) => hac (congrArg Prod.fst h).symm)
      (fun (h : (c.1,j) = b) => hbc (congrArg Prod.fst h).symm)]

/-- 三つの変更ブロック以外の頂点集合は変わらない。 -/
theorem double_swap_other (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (i : Fin k) (hia : i ≠ a.1) (hib : i ≠ b.1) (hic : i ≠ c.1) :
    blockVerts (swapArr s(a',c) (swapArr s(a,b) x.val)) i = blockVerts x.val i := by
  apply image_congr
  intro j _
  rw [swap_vertex_raw]
  rw [Equiv.swap_apply_of_ne_of_ne
    (fun (h : (i,j) = a') => hia ((congrArg Prod.fst h).trans he.symm))
    (fun (h : (i,j) = c) => hic (congrArg Prod.fst h))]
  rw [swap_vertex_raw]
  rw [Equiv.swap_apply_of_ne_of_ne
    (fun (h : (i,j) = a) => hia (congrArg Prod.fst h))
    (fun (h : (i,j) = b) => hib (congrArg Prod.fst h))]

/-- 共有ブロックの二席を同時に置換した頂点集合。 -/
theorem double_swap_shared (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    blockVerts (swapArr s(a',c) (swapArr s(a,b) x.val)) a.1 =
      insert (label x b) (insert (label x c) (sharedResidual x a a')) := by
  have hab := active_blocks x a b ha
  obtain ⟨hac,hbc⟩ := far_blocks x a b c hd
  have ca : c ≠ a := fun h => hac (congrArg (fun d : Seat k r => d.1) h).symm
  have cb : c ≠ b := fun h => hbc (congrArg (fun d : Seat k r => d.1) h).symm
  have val (j : Fin r) :
      vertexAt (swapArr s(a',c) (swapArr s(a,b) x.val)) a.1 j =
      if (a.1,j) = a then label x b else if (a.1,j) = a' then label x c
      else vertexAt x.val a.1 j := by
    rw [swap_vertex_raw,swap_vertex_raw]
    by_cases hj : (a.1,j) = a
    · rw [hj,Equiv.swap_apply_of_ne_of_ne hn (Ne.symm ca),Equiv.swap_apply_left]
      simp [hj]
    by_cases hj' : (a.1,j) = a'
    · rw [hj',Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ca cb]
      simp [hj,hj',Ne.symm hn]
    rw [Equiv.swap_apply_of_ne_of_ne hj'
      (fun (h : (a.1,j) = c) => by have e := congrArg Prod.fst h; exact hac e)]
    rw [Equiv.swap_apply_of_ne_of_ne hj
      (fun (h : (a.1,j) = b) => by have e := congrArg Prod.fst h; exact hab e)]
    simp [hj,hj',Ne.symm hn]
  have lbl (j : Fin r) :
      vertexAt x.val a.1 j = label x a' ↔ (a.1,j) = a' := by
    constructor
    · intro h
      apply Prod.ext
      · exact he
      apply x.property.1 a.1
      simpa only [label,← he] using h
    · intro h
      exact congrArg (fun d : Seat k r => label x d) h
  have lbl0 (j : Fin r) : vertexAt x.val a.1 j = label x a ↔ (a.1,j) = a := by
    constructor
    · intro h
      exact Prod.ext rfl (x.property.1 a.1 h)
    · intro h
      exact congrArg (fun d : Seat k r => label x d) h
  ext v
  rw [mem_blockVerts_iff]
  constructor
  · rintro ⟨j,rfl⟩
    rw [val]
    split_ifs with hj hj'
    · simp
    · simp
    · simp only [mem_insert,sharedResidual,mem_erase]
      exact Or.inr (Or.inr ⟨fun h => hj' ((lbl j).mp h),
        fun h => hj ((lbl0 j).mp h),mem_blockVerts_iff.mpr ⟨j,rfl⟩⟩)
  · simp only [mem_insert,sharedResidual,mem_erase]
    rintro (rfl | rfl | ⟨hne',hne,hm⟩)
    · exact ⟨a.2,by rw [val]; simp⟩
    · exact ⟨a'.2,by rw [val]; simp [he,Ne.symm hn]⟩
    · obtain ⟨j,hj⟩ := mem_blockVerts_iff.mp hm
      refine ⟨j,?_⟩
      rw [val,if_neg (fun h => hne (hj.symm.trans ((lbl0 j).mpr h))),
        if_neg (fun h => hne' (hj.symm.trans ((lbl j).mpr h)))]
      exact hj

/-- 新しい共有辺が占有されているなら、未変更ブロックとの重複が生じる。 -/
theorem occupied_shared_not_simple (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1))
    (hocc : insert (label x b) (insert (label x c) (sharedResidual x a a')) ∈ P25S1.edges x) :
    ¬ IsSimple (swapArr s(a',c) (swapArr s(a,b) x.val)) := by
  have hgamma : label x c ∉ blockVerts x.val a.1 ∪ blockVerts x.val b.1 :=
    fun h => disjoint_left.mp hd h (P23S1.label_mem x c)
  have hbeta : label x b ∉ blockVerts x.val c.1 :=
    fun h => disjoint_left.mp hd (mem_union_right _ (P23S1.label_mem x b)) h
  obtain ⟨e,heMem,heVal⟩ := mem_map.mp hocc
  obtain ⟨i,rfl⟩ := mem_family_iff.mp heMem
  change blockVerts x.val i =
    insert (label x b) (insert (label x c) (sharedResidual x a a')) at heVal
  have hcg : label x c ∈ blockVerts x.val i := by rw [heVal]; simp
  have hbg : label x b ∈ blockVerts x.val i := by rw [heVal]; simp
  have hia : i ≠ a.1 := fun h => hgamma (mem_union_left _ (h ▸ hcg))
  have hib : i ≠ b.1 := fun h => hgamma (mem_union_right _ (h ▸ hcg))
  have hic : i ≠ c.1 := fun h => hbeta (h ▸ hbg)
  intro hy
  apply hia
  apply hy.2
  rw [double_swap_other x a a' b c he i hia hib hic,
    double_swap_shared x a a' b c he hn ha hd]
  exact heVal

/-- 変更ブロックの局所検査から単純性を復元する。 -/
theorem simple_of_changed_blocks (x : SimpleArr n q k r) (y : Arr n q k r)
    (D : Finset (Fin k)) (hcard : ∀ i, (blockVerts y i).card = r)
    (hother : ∀ i, i ∉ D → blockVerts y i = blockVerts x.val i)
    (hnew : ∀ i ∈ D, blockVerts y i ∉ P25S1.edges x)
    (hinj : ∀ i ∈ D, ∀ j ∈ D, blockVerts y i = blockVerts y j → i = j) :
    IsSimple y := by
  constructor
  · intro i j l h
    exact (card_image_iff.mp (show (univ.image (vertexAt y i)).card =
      (univ : Finset (Fin r)).card by rw [← blockVerts,hcard]; simp))
      (mem_univ j) (mem_univ l) h
  · intro i j hij
    by_cases hi : i ∈ D
    · by_cases hj : j ∈ D
      · exact hinj i hi j hj hij
      · exact False.elim (hnew i hi (hij.symm ▸ (hother j hj).symm ▸ P25S1.present x j))
    · by_cases hj : j ∈ D
      · exact False.elim (hnew j hj (hij ▸ (hother i hi).symm ▸ P25S1.present x i))
      · exact x.property.2 ((hother i hi).symm.trans (hij.trans (hother j hj)))

/-- 共有出力辺が欠辺なら、非例外の同時交換は単純。 -/
theorem absent_shared_simple (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1))
    (habs : insert (label x b) (insert (label x c) (sharedResidual x a a')) ∉ P25S1.edges x) :
    IsSimple (swapArr s(a',c) (swapArr s(a,b) x.val)) := by
  let y := swapArr s(a',c) (swapArr s(a,b) x.val)
  let E := insert (label x b) (insert (label x c) (sharedResidual x a a'))
  let F := insert (label x a) (P23S1.residual x b)
  let T := insert (label x a') (P23S1.residual x c)
  have ey : blockVerts y a.1 = E := double_swap_shared x a a' b c he hn ha hd
  have fy : blockVerts y b.1 = F := by
    rw [double_swap_first_external x a a' b c he ha hd]
    change blockVerts (moved x a b) b.1 = F
    rw [moved_comm,moved_first x b a (active_blocks x a b ha).symm]
    rfl
  have ty : blockVerts y c.1 = T := by
    rw [double_swap_second_external x a a' b c he hn ha hd]
    change blockVerts (moved x a' c) c.1 = T
    rw [moved_comm,moved_first x c a' (active_blocks x a' c hc).symm]
    rfl
  have aa : label x a ≠ label x a' := by
    intro h
    apply hn
    apply Prod.ext he
    apply x.property.1 a.1
    simpa only [label,← he] using h
  have betaA := active_out x a b ha
  have gammaAB : label x c ∉ blockVerts x.val a.1 ∪ blockVerts x.val b.1 :=
    fun h => disjoint_left.mp hd h (P23S1.label_mem x c)
  have betaC : label x b ∉ blockVerts x.val c.1 :=
    fun h => disjoint_left.mp hd (mem_union_right _ (P23S1.label_mem x b)) h
  have alphaC : label x a ∉ blockVerts x.val c.1 :=
    fun h => disjoint_left.mp hd (mem_union_left _ (P23S1.label_mem x a)) h
  have gammaA : label x c ≠ label x a := fun h =>
    gammaAB (mem_union_left _ (h.symm ▸ P23S1.label_mem x a))
  have betaA' : label x b ≠ label x a' := fun h =>
    betaA (h.symm ▸ (he.symm ▸ P23S1.label_mem x a'))
  have bg : label x b ≠ label x c := fun h => betaC (h.symm ▸ P23S1.label_mem x c)
  have gR : label x c ∉ sharedResidual x a a' := fun h =>
    gammaAB (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase h)))
  have bR : label x b ∉ sharedResidual x a a' := fun h =>
    betaA (mem_of_mem_erase (mem_of_mem_erase h))
  have ec : E.card = r := by
    dsimp [E]
    rw [card_insert_of_not_mem (by simp [bg,bR]),card_insert_of_not_mem gR,
      sharedResidual_card x a a' he hn]
    have hr : 2 ≤ r := by
      have ne : a.2 ≠ a'.2 := fun h => hn (Prod.ext he h)
      have h1 := a.2.isLt
      have h2 := a'.2.isLt
      have h3 : a.2.val ≠ a'.2.val := fun h => ne (Fin.ext h)
      omega
    omega
  have ef : E ≠ F := by
    intro h
    have hm : label x c ∈ F := h ▸ (show label x c ∈ E by simp [E])
    rcases mem_insert.mp hm with h | h
    · exact gammaA h
    · exact gammaAB (mem_union_right _ (mem_of_mem_erase h))
  have et : E ≠ T := by
    intro h
    have hm : label x b ∈ T := h ▸ (show label x b ∈ E by simp [E])
    rcases mem_insert.mp hm with h | h
    · exact betaA' h
    · exact betaC (mem_of_mem_erase h)
  have ft : F ≠ T := by
    intro h
    have hm : label x a ∈ T := h ▸ (show label x a ∈ F by simp [F])
    rcases mem_insert.mp hm with h | h
    · exact aa h
    · exact alphaC (mem_of_mem_erase h)
  apply simple_of_changed_blocks x y {a.1,b.1,c.1}
  · intro i
    by_cases hi : i = a.1
    · rw [hi,ey]; exact ec
    by_cases hj : i = b.1
    · rw [hj,double_swap_first_external x a a' b c he ha hd]
      exact card_blockVerts ha.choose _
    by_cases hl : i = c.1
    · rw [hl,double_swap_second_external x a a' b c he hn ha hd]
      exact card_blockVerts hc.choose _
    rw [double_swap_other x a a' b c he i hi hj hl]
    exact card_blockVerts x.property _
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    exact double_swap_other x a a' b c he i hi.1 hi.2.1 hi.2.2
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ey]; exact habs
    · rw [fy]; exact (P25S1.activeFree x b a (by rwa [Sym2.eq_swap])).2
    · rw [ty]; exact (P25S1.activeFree x c a' (by rwa [Sym2.eq_swap])).2
  · intro i hi j hj hij
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp_all only [ey,fy,ty,ne_eq,not_false_eq_true,not_true_eq_false]

/-- 非例外の単純性判定。同時交換失敗は新しい共有辺の占有と同値。 -/
theorem far_failure_iff_occupied (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    (¬ IsSimple (swapArr s(a',c) (swapArr s(a,b) x.val))) ↔
      insert (label x b) (insert (label x c) (sharedResidual x a a')) ∈ P25S1.edges x := by
  constructor
  · intro h
    by_contra habs
    exact h (absent_shared_simple x a a' b c he hn ha hc hd habs)
  · exact occupied_shared_not_simple x a a' b c he hn ha hd

/-- 原稿の hfar を実際の配置について証明。 -/
theorem matchingCoeff_eq_occupancy_far (x : SimpleArr n q k r) (a a' b c : Seat k r)
    (he : a.1 = a'.1) (hn : a ≠ a') (ha : Active s(a,b) x) (hc : Active s(a',c) x)
    (hd : Disjoint (blockVerts x.val a.1 ∪ blockVerts x.val b.1) (blockVerts x.val c.1)) :
    matchingCoeff x a a' b c = sharedOccupancy x a a' b c := by
  rw [far_matchingCoeff x a a' b c he hn ha hc hd,
    far_sharedOccupancy x a a' b c he ha hc hd]
  simp only [far_failure_iff_occupied x a a' b c he hn ha hc hd]

/-- 実際の配置に対する shared。配置上の仮定はなく、23 の G 評価だけを入力とする。 -/
theorem matchingM_shared (f : RHM.State n r q → ℝ) (x : SimpleArr n q k r)
    (p γ : ℝ) (hγ : 0 ≤ γ)
    (hG : ∀ R : Finset (Fin n), R.card = r-2 →
      NormBound (P23S1.Gmat (P25S1.edges x) p (label x) R) γ) :
    |matchingM f x - p *
      ((∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a) ^ 2) -
        ∑ a, RHM.Seats.z f x a ^ 2)| ≤
      (γ + Real.sqrt ((2*(r:ℝ)^2*q) * ((n:ℝ)*q))) * ((r : ℝ) - 1) *
        ∑ a, csq (RHM.Seats.u f x a) := by
  apply matchingM_shared_of_G f x p γ hγ hG
  intro a a' he hn b c ha hc hd
  exact matchingCoeff_eq_occupancy_far x a a' b c he hn ha hc hd

end Regroup

/-! ### `μ` 平均と下界 -/

section Average

variable {Ω : Type*} [Fintype Ω]

/-- 状態ごとの評価 `|M_ω − p Q_ω + p D_ω| ≤ K_ω W_ω` を重み `μ ≥ 0` で平均する。
`Q` はブロック平方和、`D = Σ_a z_a²`、`W = Σ_a ‖u_a‖²`。 -/
theorem shared_avg_abs_le (μ M Q D K W : Ω → ℝ) (p : ℝ) (r : ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (h : ∀ ω, |M ω - p * (Q ω - D ω)| ≤ K ω * ((r : ℝ) - 1) * W ω) :
    |∑ ω, μ ω * M ω - p * (∑ ω, μ ω * Q ω - ∑ ω, μ ω * D ω)| ≤
      ((r : ℝ) - 1) * ∑ ω, μ ω * (K ω * W ω) := by
  have e : ∑ ω, μ ω * M ω - p * (∑ ω, μ ω * Q ω - ∑ ω, μ ω * D ω) =
      ∑ ω, μ ω * (M ω - p * (Q ω - D ω)) := by
    have hQ : ∑ ω, μ ω * (p * Q ω) = p * ∑ ω, μ ω * Q ω := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    have hD : ∑ ω, μ ω * (p * D ω) = p * ∑ ω, μ ω * D ω := by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    simp only [mul_sub, sum_sub_distrib]
    rw [hQ, hD]
  rw [e, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (hμ ω)]
  calc μ ω * |M ω - p * (Q ω - D ω)| ≤ μ ω * (K ω * ((r : ℝ) - 1) * W ω) :=
        mul_le_mul_of_nonneg_left (h ω) (hμ ω)
    _ = ((r : ℝ) - 1) * (μ ω * (K ω * W ω)) := by ring

/-- 下界：`p ≥ 0` とブロック平方の非負性から `M ≥ −p Z₀ − 誤差`。 -/
theorem shared_avg_lower (μ M Q D K W : Ω → ℝ) (p : ℝ) (r : ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hp : 0 ≤ p) (hQ : ∀ ω, 0 ≤ Q ω)
    (h : ∀ ω, |M ω - p * (Q ω - D ω)| ≤ K ω * ((r : ℝ) - 1) * W ω) :
    -(p * ∑ ω, μ ω * D ω) - ((r : ℝ) - 1) * ∑ ω, μ ω * (K ω * W ω) ≤
      ∑ ω, μ ω * M ω := by
  have h' := shared_avg_abs_le μ M Q D K W p r hμ h
  have hQ0 : 0 ≤ ∑ ω, μ ω * Q ω := sum_nonneg fun ω _ => mul_nonneg (hμ ω) (hQ ω)
  have := (abs_le.1 h').1
  nlinarith [mul_nonneg hp hQ0]

end Average

/-! ### NS/2 単位への換算と SeatGapBounds への代入 -/

/-- 14 の展開 `‖Lf‖² ≥ Z₀ − S + M − K S + NSJ/2`（`J ≥ 0`）と `shared` の下界
`M ≥ −p Z₀ − errM` から、`u = 1−p`、`Z = 2Z₀/(NS)`、`E = 2‖Lf‖²/(NS)` で
`uZ − c ≤ E`、`c = 2 errM/(NS) + 2(1+K)/N`。 -/
theorem gap_unit_of_expand_shared {N S L Z₀ M J K errM p : ℝ} (hN : 0 < N) (hS : 0 < S)
    (expand : Z₀ - S + M - K * S + N * S * J / 2 ≤ L) (hJ : 0 ≤ J)
    (shared : -(p * Z₀) - errM ≤ M) :
    (1 - p) * (2 * Z₀ / (N * S)) - (2 * errM / (N * S) + 2 * (1 + K) / N) ≤
      2 * L / (N * S) := by
  have hNS : 0 < N * S := mul_pos hN hS
  have hL : (1 - p) * Z₀ - errM - (1 + K) * S ≤ L := by nlinarith [mul_nonneg hNS.le hJ]
  have e : (1 - p) * (2 * Z₀ / (N * S)) - (2 * errM / (N * S) + 2 * (1 + K) / N) =
      2 * ((1 - p) * Z₀ - errM - (1 + K) * S) / (N * S) := by
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hNS.le

/-- 第三席の評価 `u² − a ≤ Z`（25 / `RHM.seat_lower_of_two_counts`）と合わせて
`E ≥ u³ − u a − c`。`RHM.gap_lower_of_seat_shared` に `b := c` を代入した形。 -/
theorem gap_lower_of_expand_seat_shared {N S L Z₀ M J K errM p a : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hp : p ≤ 1)
    (seat : (1 - p) ^ 2 - a ≤ 2 * Z₀ / (N * S))
    (expand : Z₀ - S + M - K * S + N * S * J / 2 ≤ L) (hJ : 0 ≤ J)
    (shared : -(p * Z₀) - errM ≤ M) :
    (1 - p) ^ 3 - (1 - p) * a - (2 * errM / (N * S) + 2 * (1 + K) / N) ≤
      2 * L / (N * S) :=
  RHM.gap_lower_of_seat_shared (by linarith) seat
    (gap_unit_of_expand_shared hN hS expand hJ shared)

section ActualMean
open RHM.Seats RHM.P12S1 RHM.P12S2 Classical
variable {n q k r : ℕ}

/-- 実際の配置上の有限 shared 誤差。 -/
def matchingError (f : RHM.State n r q → ℝ) (γ : SimpleArr n q k r → ℝ) : ℝ :=
  RHM.mean fun x =>
    (γ x + Real.sqrt ((2*(r:ℝ)^2*q) * ((n:ℝ)*q))) * ((r:ℝ)-1) *
      ∑ a, csq (RHM.Seats.u f x a)

theorem matchingM_mean_lower (f : RHM.State n r q → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (γ : SimpleArr n q k r → ℝ) (hγ : ∀ x, 0 ≤ γ x)
    (hG : ∀ x (R : Finset (Fin n)), R.card = r-2 →
      NormBound (P23S1.Gmat (P25S1.edges x) p (label x) R) (γ x)) :
    -(p * RHM.Seats.Z₀ (k := k) f) - matchingError f γ ≤ RHM.Seats.M (k := k) f := by
  have hpoint (x : SimpleArr n q k r) := matchingM_shared f x p (γ x) (hγ x) (hG x)
  have hlo (x : SimpleArr n q k r) :
      -(p * ∑ a, RHM.Seats.z f x a ^ 2) -
        ((γ x + Real.sqrt ((2*(r:ℝ)^2*q) * ((n:ℝ)*q))) * ((r:ℝ)-1) *
          ∑ a, csq (RHM.Seats.u f x a)) ≤ matchingM f x := by
    have h := (abs_le.mp (hpoint x)).1
    have hQ : 0 ≤ ∑ B : Fin k, (∑ a ∈ seatsOf Prod.fst B, RHM.Seats.z f x a)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg hp hQ]
  have hh := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => hlo x)
    (show (0:ℝ) ≤ Fintype.card (SimpleArr n q k r) by positivity)
  simpa only [RHM.Seats.Z₀,matchingError,RHM.Seats.M,matchingM,RHM.mean,
    sum_sub_distrib,sum_neg_distrib,← mul_sum,sub_div,neg_div,mul_div_assoc] using hh

/-- 14 の有限展開と25の席下界を引数にし、実際の shared 下界を内部で適用。 -/
theorem gap_lower_of_matching (f : RHM.State n r q → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (γ : SimpleArr n q k r → ℝ) (hγ : ∀ x, 0 ≤ γ x)
    (hG : ∀ x (R : Finset (Fin n)), R.card = r-2 →
      NormBound (P23S1.Gmat (P25S1.edges x) p (label x) R) (γ x))
    {N S L J K a : ℝ} (hN : 0 < N) (hS : 0 < S)
    (seat : (1-p)^2-a ≤ 2*RHM.Seats.Z₀ (k := k) f/(N*S))
    (expand : RHM.Seats.Z₀ (k := k) f-S+RHM.Seats.M (k := k) f-K*S+N*S*J/2 ≤ L)
    (hJ : 0 ≤ J) :
    (1-p)^3-(1-p)*a-(2*matchingError f γ/(N*S)+2*(1+K)/N) ≤ 2*L/(N*S) := by
  exact gap_lower_of_expand_seat_shared hN hS hp1 seat expand hJ
    (matchingM_mean_lower f p hp γ hγ hG)

end ActualMean

end

end RHM.Parts.P26S2
