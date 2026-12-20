import RHM.Parts.P17S1
import RHM.Seats
import RHM.MatrixBounds.L2

/-!
# RHM-23-1：疎側で F と G の絶対行和を数える

main.tex の「From local counts to operator norms」（親チケット23の参照 7f61b43 L313-332）、
式 (trace) の疎側段落：

  For `p → 0`, each row has at most `qΔ` occurrences of `Q+γ` and at most `qΔ` of `W+β` …
  The same bound holds for `R+β+γ`. Use absolute row sums and (sparse).

と報告07の証明 I・式 (S)。各状態で `Δ = max_{|I|=r-1} Y_I` を取り、点ごとに

  `‖F‖ ≤ 2qΔ + 2pN`、`‖G^R‖ ≤ qΔ + pN`、
  `(‖F‖ + max_R ‖G^R‖)/N ≤ 3Δ/n + 3p`（`N = nq`）

を示す。重み付き平均（`E_*`）へは状態ごとの不等式を線形に平均するだけで、最大を期待値の外へ
出さない。19 の疎側出力 `E_*[Δ/n] → 0`（式 (sparse)）と `p → 0` から `E_*[…] → 0` が従う。

抽象化：頂点の有限型 `α`、座席の有限型 `σ`、存在辺の集合 `E : Finset (Finset α)`、
座席の選択頂点 `β : σ → α` と残余集合 `Q : σ → Finset α`。重複を含む追加 `X_{I+v}` は 0。
座席の性質（`IsSeating`）は引数に取り、`RHM.State` の辺集合と次数の橋渡しを末尾に置く。
ここで `k = r-1`、`q` は配置側の次数（疎側の向きの選択は 10 の補集合対応が与える）。
-/

namespace RHM.Parts.P23S1

open Finset RHM.MatrixBounds
open scoped Matrix.L2OpNorm

set_option linter.unusedSectionVars false

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### コードグリーと追加指標 -/

/-- `Y_I`：`I` を含む存在辺の数（`I` の外の頂点 `v` で `I+v ∈ E` となるもの）。 -/
def codeg (E : Finset (Finset α)) (I : Finset α) : ℕ :=
  #(univ.filter fun v => v ∉ I ∧ insert v I ∈ E)

/-- 状態ごとの `Δ = max_{|I|=k} Y_I`（`k = r-1`）。 -/
def maxCodeg (E : Finset (Finset α)) (k : ℕ) : ℕ :=
  (univ.powersetCard k).sup (codeg E)

theorem codeg_le_maxCodeg (E : Finset (Finset α)) {k : ℕ} {I : Finset α} (hI : I.card = k) :
    codeg E I ≤ maxCodeg E k :=
  le_sup (f := codeg E) (mem_powersetCard_univ.2 hI)

/-- 追加指標 `X_{I+v}`。`v ∈ I`（重複）なら 0。 -/
def ind (E : Finset (Finset α)) (I : Finset α) (v : α) : ℝ :=
  if v ∉ I ∧ insert v I ∈ E then 1 else 0

/-- 二頂点追加指標 `X_{R+b+c}`。重複（`b ∈ R`、`c ∈ R`、`b = c`）なら 0。 -/
def ind2 (E : Finset (Finset α)) (R : Finset α) (b c : α) : ℝ :=
  if b ∉ R ∧ c ∉ R ∧ b ≠ c ∧ insert b (insert c R) ∈ E then 1 else 0

theorem ind_nonneg (E : Finset (Finset α)) (I : Finset α) (v : α) : 0 ≤ ind E I v := by
  unfold ind; split_ifs <;> norm_num

theorem ind2_symm (E : Finset (Finset α)) (R : Finset α) (b c : α) :
    ind2 E R b c = ind2 E R c b := by
  unfold ind2
  rw [Finset.insert_comm b c R]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, Ne.symm h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, Ne.symm h3, h4⟩

/-- `b ∉ R` のとき `X_{R+b+c} = X_{(R+b)+c}`、`b ∈ R` のとき 0。 -/
theorem ind2_le_ind (E : Finset (Finset α)) (R : Finset α) (b c : α) :
    ind2 E R b c ≤ if b ∈ R then 0 else ind E (insert b R) c := by
  unfold ind2 ind
  by_cases hb : b ∈ R
  · simp [hb]
  · simp only [hb, if_false, not_false_eq_true, true_and]
    by_cases h : c ∉ R ∧ b ≠ c ∧ insert b (insert c R) ∈ E
    · obtain ⟨hc, hbc, hE⟩ := h
      have h' : c ∉ insert b R ∧ insert c (insert b R) ∈ E := by
        refine ⟨?_, ?_⟩
        · simp only [mem_insert, not_or]; exact ⟨Ne.symm hbc, hc⟩
        · rwa [Finset.insert_comm]
      simp [hc, hbc, hE, h']
    · rw [if_neg h]; split_ifs <;> norm_num

/-! ### 座席の性質（引数に取る前提） -/

/-- 単純な配置の座席：各座席の残余は `k` 頂点、入力辺 `Q_i+β_i` は存在、
座席は（選択頂点, 残余）で決まり、各頂点の次数は `q` 以下。 -/
structure IsSeating {σ : Type*} (E : Finset (Finset α)) (k q : ℕ) (β : σ → α)
    (Q : σ → Finset α) : Prop where
  card_Q : ∀ i, (Q i).card = k
  input : ∀ i, β i ∉ Q i ∧ insert (β i) (Q i) ∈ E
  inj : ∀ i j, β i = β j → Q i = Q j → i = j
  degree : ∀ v, #(E.filter fun e => v ∈ e) ≤ q

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {E : Finset (Finset α)} {k q : ℕ} {β : σ → α} {Q : σ → Finset α}

theorem insert_inj_of_not_mem {v : α} {A B : Finset α} (hA : v ∉ A) (hB : v ∉ B)
    (h : insert v A = insert v B) : A = B := by
  rw [← erase_insert hA, ← erase_insert hB, h]

/-- 選択頂点が `v` の座席は `q` 個以下。 -/
theorem card_seats_at_le (hS : IsSeating E k q β Q) (v : α) :
    #(univ.filter fun j => β j = v) ≤ q := by
  refine le_trans ?_ (hS.degree v)
  refine card_le_card_of_injOn (fun j => insert (β j) (Q j)) ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter]
    exact ⟨(hS.input j).2, hj ▸ mem_insert_self _ _⟩
  · intro i hi j hj hij
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hi hj
    have hβ : β i = β j := hi.trans hj.symm
    simp only at hij
    rw [hβ] at hij
    exact hS.inj i j hβ
      (insert_inj_of_not_mem (hβ ▸ (hS.input i).1) (hS.input j).1 hij)

/-- **第一の計数**（`Q_i+β_j` 型、および `R+β_i+β_j` 型）：`|I| = k` の固定集合 `I` に対し、
`I+β_j` が存在辺となる座席 `j` は `q·Y_I ≤ qΔ` 個以下。 -/
theorem card_append_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {I : Finset α} (hI : I.card = k) :
    #(univ.filter fun j => β j ∉ I ∧ insert (β j) I ∈ E) ≤ q * Δ := by
  have h := card_le_mul_card_image_of_maps_to (f := β)
    (t := univ.filter fun v => v ∉ I ∧ insert v I ∈ E)
    (s := univ.filter fun j => β j ∉ I ∧ insert (β j) I ∈ E)
    (fun j hj => by simpa using hj) q
    (fun v _ => le_trans (card_le_card (fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2))
      (card_seats_at_le hS v))
  exact h.trans (Nat.mul_le_mul_left q (hΔ I hI))

/-- **第二の計数**（`W+β` 型）：固定座席 `i` について、`Q_j+β_i` が存在辺となる座席 `j` は
`qΔ` 個以下。`β_i` を含む存在辺 `e`（`q` 個以下）を選ぶと `Q_j = e - β_i` が決まり、
その残余を持つ座席は `Y_{e-β_i} ≤ Δ` 個以下。 -/
theorem card_link_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) (v : α) :
    #(univ.filter fun j => v ∉ Q j ∧ insert v (Q j) ∈ E) ≤ q * Δ := by
  have h := card_le_mul_card_image_of_maps_to (f := fun j => insert v (Q j))
    (t := E.filter fun e => v ∈ e)
    (s := univ.filter fun j => v ∉ Q j ∧ insert v (Q j) ∈ E)
    (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨hj.2, mem_insert_self _ _⟩) Δ ?_
  · rw [mul_comm]; exact h.trans (Nat.mul_le_mul_left Δ (hS.degree v))
  · intro e _
    set F := (univ.filter fun j => v ∉ Q j ∧ insert v (Q j) ∈ E).filter
      fun j => insert v (Q j) = e
    rcases F.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
    · rw [h0]; exact Nat.zero_le _
    have hmem : ∀ j ∈ F, v ∉ Q j ∧ insert v (Q j) = e := by
      intro j hj
      simp only [F, mem_filter, mem_univ, true_and] at hj
      exact ⟨hj.1.1, hj.2⟩
    have hQ : ∀ j ∈ F, Q j = Q j0 := fun j hj =>
      insert_inj_of_not_mem (hmem j hj).1 (hmem j0 hj0).1
        ((hmem j hj).2.trans (hmem j0 hj0).2.symm)
    refine le_trans ?_ (hΔ (Q j0) (hS.card_Q j0))
    refine card_le_card_of_injOn β ?_ ?_
    · intro j hj
      have := hS.input j
      rw [hQ j hj] at this
      simpa using this
    · intro i hi j hj hij
      exact hS.inj i j hij ((hQ i hi).trans (hQ j hj).symm)

/-! ### 行列 F, G^R と成分評価 -/

/-- `F_ij = (1 - X_{Q_i+β_j})(1 - X_{Q_j+β_i}) - (1-p)²`。 -/
def Fmat (E : Finset (Finset α)) (p : ℝ) (β : σ → α) (Q : σ → Finset α) : Matrix σ σ ℝ :=
  fun i j => (1 - ind E (Q i) (β j)) * (1 - ind E (Q j) (β i)) - (1 - p) ^ 2

/-- `G^R_ij = X_{R+β_i+β_j} - p`。 -/
def Gmat (E : Finset (Finset α)) (p : ℝ) (β : σ → α) (R : Finset α) : Matrix σ σ ℝ :=
  fun i j => ind2 E R (β i) (β j) - p

theorem Fmat_symm (p : ℝ) : IsSymm (Fmat E p β Q) := by
  intro i j; unfold Fmat; ring

theorem Gmat_symm (p : ℝ) (R : Finset α) : IsSymm (Gmat E p β R) := by
  intro i j; unfold Gmat; rw [ind2_symm]

theorem ind_cases (E : Finset (Finset α)) (I : Finset α) (v : α) :
    ind E I v = 0 ∨ ind E I v = 1 := by
  unfold ind; split_ifs <;> simp

theorem ind2_cases (E : Finset (Finset α)) (R : Finset α) (b c : α) :
    ind2 E R b c = 0 ∨ ind2 E R b c = 1 := by
  unfold ind2; split_ifs <;> simp

/-- `a, b ∈ {0,1}`、`0 ≤ p ≤ 1` で `|(1-a)(1-b) - (1-p)²| ≤ a + b + 2p`。 -/
theorem abs_F_entry_le {a b p : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : |(1 - a) * (1 - b) - (1 - p) ^ 2| ≤ a + b + 2 * p := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rw [abs_le] <;> constructor <;> nlinarith

/-- `a ∈ {0,1}`、`0 ≤ p` で `|a - p| ≤ a + p`。 -/
theorem abs_G_entry_le {a p : ℝ} (ha : a = 0 ∨ a = 1) (hp0 : 0 ≤ p) :
    |a - p| ≤ a + p := by
  rcases ha with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith

theorem sum_ind_eq_card (E : Finset (Finset α)) (f : σ → Finset α) (g : σ → α) :
    ∑ j, ind E (f j) (g j) =
      (#(univ.filter fun j => g j ∉ f j ∧ insert (g j) (f j) ∈ E) : ℝ) := by
  unfold ind
  rw [← sum_boole]

/-! ### 絶対行和 -/

/-- **F の絶対行和**：`Σ_j |F_ij| ≤ 2qΔ + 2pN`（`N = card σ`）。 -/
theorem rowAbsSum_Fmat_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : σ) :
    rowAbsSum (Fmat E p β Q) i ≤ 2 * (q * Δ : ℝ) + 2 * p * Fintype.card σ := by
  unfold rowAbsSum Fmat
  calc ∑ j, |(1 - ind E (Q i) (β j)) * (1 - ind E (Q j) (β i)) - (1 - p) ^ 2|
      ≤ ∑ j, (ind E (Q i) (β j) + ind E (Q j) (β i) + 2 * p) :=
        sum_le_sum fun j _ => abs_F_entry_le (ind_cases _ _ _) (ind_cases _ _ _) hp0 hp1
    _ = ∑ j, ind E (Q i) (β j) + ∑ j, ind E (Q j) (β i) + 2 * p * Fintype.card σ := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ (q * Δ : ℝ) + (q * Δ : ℝ) + 2 * p * Fintype.card σ := by
        gcongr
        · rw [sum_ind_eq_card E (fun _ => Q i) β]
          exact_mod_cast card_append_le hS hΔ (hS.card_Q i)
        · rw [sum_ind_eq_card E Q (fun _ => β i)]
          exact_mod_cast card_link_le hS hΔ (β i)
    _ = 2 * (q * Δ : ℝ) + 2 * p * Fintype.card σ := by ring

/-- **G^R の絶対行和**：`|R| + 1 = k` なら `Σ_j |G^R_ij| ≤ qΔ + pN`。`β_i ∈ R` の行は
指標が全て 0。r = 2（`R = ∅`、`k = 1`）を含む。 -/
theorem rowAbsSum_Gmat_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p)
    {R : Finset α} (hR : R.card + 1 = k) (i : σ) :
    rowAbsSum (Gmat E p β R) i ≤ (q * Δ : ℝ) + p * Fintype.card σ := by
  unfold rowAbsSum Gmat
  have hsum : ∑ j, ind2 E R (β i) (β j) ≤ (q * Δ : ℝ) := by
    by_cases hb : β i ∈ R
    · have : ∀ j, ind2 E R (β i) (β j) = 0 := fun j => by
        unfold ind2; simp [hb]
      simp only [this, sum_const_zero]; positivity
    · calc ∑ j, ind2 E R (β i) (β j) ≤ ∑ j, ind E (insert (β i) R) (β j) :=
            sum_le_sum fun j _ => by
              have := ind2_le_ind E R (β i) (β j); rwa [if_neg hb] at this
        _ ≤ (q * Δ : ℝ) := by
            rw [sum_ind_eq_card E (fun _ => insert (β i) R) β]
            have hc : (insert (β i) R).card = k := by rw [card_insert_of_not_mem hb, hR]
            exact_mod_cast card_append_le hS hΔ hc
  calc ∑ j, |ind2 E R (β i) (β j) - p| ≤ ∑ j, (ind2 E R (β i) (β j) + p) :=
        sum_le_sum fun j _ => abs_G_entry_le (ind2_cases _ _ _ _) hp0
    _ = ∑ j, ind2 E R (β i) (β j) + p * Fintype.card σ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ (q * Δ : ℝ) + p * Fintype.card σ := by linarith

/-! ### 作用素ノルム（点ごと、状態ごとの Δ） -/

theorem normBound_Fmat (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    NormBound (Fmat E p β Q) (2 * (q * Δ : ℝ) + 2 * p * Fintype.card σ) :=
  symm_rowAbsSum _ (Fmat_symm p) (by positivity) (rowAbsSum_Fmat_le hS hΔ hp0 hp1)

theorem normBound_Gmat (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p)
    {R : Finset α} (hR : R.card + 1 = k) :
    NormBound (Gmat E p β R) ((q * Δ : ℝ) + p * Fintype.card σ) :=
  symm_rowAbsSum _ (Gmat_symm p R) (by positivity) (rowAbsSum_Gmat_le hS hΔ hp0 hR)

/-- `‖F‖ ≤ 2qΔ + 2pN`（Mathlib の ℓ² 作用素ノルム）。 -/
theorem norm_Fmat_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖Fmat E p β Q‖ ≤ 2 * (q * Δ : ℝ) + 2 * p * Fintype.card σ :=
  l2_opNorm_le_of_normBound _ (by positivity) (normBound_Fmat hS hΔ hp0 hp1)

/-- `‖G^R‖ ≤ qΔ + pN`。 -/
theorem norm_Gmat_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p)
    {R : Finset α} (hR : R.card + 1 = k) :
    ‖Gmat E p β R‖ ≤ (q * Δ : ℝ) + p * Fintype.card σ :=
  l2_opNorm_le_of_normBound _ (by positivity) (normBound_Gmat hS hΔ hp0 hR)

/-- 根の最大（状態内）：`max_{|R|=k-1} ‖G^R‖ ≤ qΔ + pN`。 -/
theorem iSup_norm_Gmat_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) :
    (⨆ R : {R : Finset α // R.card + 1 = k}, ‖Gmat E p β R.1‖)
      ≤ (q * Δ : ℝ) + p * Fintype.card σ :=
  Real.iSup_le (fun R => norm_Gmat_le hS hΔ hp0 R.2) (by positivity)

/-- 正規化の算術：`N = nq`、`n > 0` なら `(c qΔ + c' p N)/N ≤ cΔ/n + c' p`。`q = 0` も含む。 -/
theorem div_seats_le {n q Δ c c' p N : ℝ} (hn : 0 < n) (hq : 0 ≤ q) (hΔ : 0 ≤ Δ)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hp : 0 ≤ p) (hN : N = n * q) (X : ℝ)
    (hX : X ≤ c * (q * Δ) + c' * p * N) :
    X / N ≤ c * Δ / n + c' * p := by
  rcases hq.eq_or_lt with h0 | hqpos
  · subst h0; rw [hN, mul_zero, div_zero]; positivity
  · have hNpos : 0 < N := by rw [hN]; positivity
    rw [div_le_iff₀ hNpos]
    calc X ≤ c * (q * Δ) + c' * p * N := hX
      _ = (c * Δ / n + c' * p) * N := by rw [hN]; field_simp; ring

/-- **式 (S)（報告07）**：状態ごとの `Δ` で
`(‖F‖ + max_R ‖G^R‖)/N ≤ 3Δ/n + 3p`、`N = card σ = nq`。 -/
theorem trace_sparse_pointwise (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) (hN : (Fintype.card σ : ℝ) = n * q) :
    (‖Fmat E p β Q‖ + ⨆ R : {R : Finset α // R.card + 1 = k}, ‖Gmat E p β R.1‖)
        / Fintype.card σ ≤ 3 * (Δ : ℝ) / n + 3 * p := by
  have hF := norm_Fmat_le hS hΔ hp0 hp1
  have hG := iSup_norm_Gmat_le hS hΔ hp0
  exact div_seats_le (c := 3) (c' := 3) (Nat.cast_pos.2 hn) (Nat.cast_nonneg q)
    (Nat.cast_nonneg Δ) (by norm_num) (by norm_num) hp0 hN _ (by linarith)

/-- F 単独：`‖F‖/N ≤ 2Δ/n + 2p`。 -/
theorem normF_div_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) (hN : (Fintype.card σ : ℝ) = n * q) :
    ‖Fmat E p β Q‖ / Fintype.card σ ≤ 2 * (Δ : ℝ) / n + 2 * p :=
  div_seats_le (c := 2) (c' := 2) (Nat.cast_pos.2 hn) (Nat.cast_nonneg q)
    (Nat.cast_nonneg Δ) (by norm_num) (by norm_num) hp0 hN _ (norm_Fmat_le hS hΔ hp0 hp1)

/-- G 単独：`max_R ‖G^R‖/N ≤ Δ/n + p`。 -/
theorem normG_div_le (hS : IsSeating E k q β Q) {Δ : ℕ}
    (hΔ : ∀ J : Finset α, J.card = k → codeg E J ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p)
    {n : ℕ} (hn : 0 < n) (hN : (Fintype.card σ : ℝ) = n * q) :
    (⨆ R : {R : Finset α // R.card + 1 = k}, ‖Gmat E p β R.1‖) / Fintype.card σ
      ≤ 1 * (Δ : ℝ) / n + 1 * p :=
  div_seats_le (c := 1) (c' := 1) (Nat.cast_pos.2 hn) (Nat.cast_nonneg q)
    (Nat.cast_nonneg Δ) (by norm_num) (by norm_num) hp0 hN _
    (by have := iSup_norm_Gmat_le hS hΔ hp0; linarith)

/-- 状態ごとの最大 `Δ = maxCodeg E k` は `hΔ` を満たす。 -/
theorem maxCodeg_spec (E : Finset (Finset α)) (k : ℕ) :
    ∀ J : Finset α, J.card = k → codeg E J ≤ maxCodeg E k :=
  fun _ hJ => codeg_le_maxCodeg E hJ

/-! ### 重み付き平均（E_*）への接続 -/

/-- 点ごとの評価 `Φ x ≤ a·D x + b` を確率重みで平均する。最大は各状態の内側に残る。 -/
theorem weighted_le_of_pointwise {Ω : Type*} (s : Finset Ω) (w Φ D : Ω → ℝ) {a b : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (h : ∀ x ∈ s, Φ x ≤ a * D x + b) :
    ∑ x ∈ s, w x * Φ x ≤ a * ∑ x ∈ s, w x * D x + b := by
  calc ∑ x ∈ s, w x * Φ x ≤ ∑ x ∈ s, w x * (a * D x + b) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hw x hx)
    _ = a * ∑ x ∈ s, w x * D x + b * ∑ x ∈ s, w x := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
    _ = a * ∑ x ∈ s, w x * D x + b := by rw [hw1, mul_one]

/-- **疎側の結論（有限形）**。状態 `x` ごとに存在辺 `E x`、座席内容 `β x, Q x` を持ち、
`Δ x = maxCodeg (E x) k`。確率重み `w`（`E_*` では `w x = μ(x)Σ_t g_t²/S`）について

  `E_w[(‖F‖ + max_R ‖G^R‖)/N] ≤ 3·E_w[Δ/n] + 3p`。

右辺第一項が 19 の疎側出力 `E_*(Δ/n)` そのもの。 -/
theorem trace_sparse_weighted {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (E : Ω → Finset (Finset α)) (β : Ω → σ → α) (Q : Ω → σ → Finset α)
    (hS : ∀ x ∈ s, IsSeating (E x) k q (β x) (Q x))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) (hN : (Fintype.card σ : ℝ) = n * q) :
    ∑ x ∈ s, w x * ((‖Fmat (E x) p (β x) (Q x)‖ +
        ⨆ R : {R : Finset α // R.card + 1 = k}, ‖Gmat (E x) p (β x) R.1‖)
          / Fintype.card σ)
      ≤ 3 * ∑ x ∈ s, w x * ((maxCodeg (E x) k : ℝ) / n) + 3 * p := by
  refine weighted_le_of_pointwise s w _ _ hw hw1 fun x hx => ?_
  have := trace_sparse_pointwise (hS x hx) (maxCodeg_spec (E x) k) hp0 hp1 hn hN
  calc _ ≤ 3 * (maxCodeg (E x) k : ℝ) / n + 3 * p := this
    _ = 3 * ((maxCodeg (E x) k : ℝ) / n) + 3 * p := by ring

/-- 漸近形：任意の添字列（次数・観測量 `f` を任意に選んだ列を含む）で、非負量 `Φ i` が
`Φ i ≤ 3 e i + 3 p i` を満たし、`e i = E_*[Δ/n] → 0`（19）、`p i → 0` なら `Φ i → 0`。
一様性は「任意の列で成立」の形で背理法（30）に渡す。 -/
theorem tendsto_zero_of_sparse {ι : Type*} {l : Filter ι} (Φ e p : ι → ℝ)
    (hΦ0 : ∀ i, 0 ≤ Φ i) (hΦ : ∀ i, Φ i ≤ 3 * e i + 3 * p i)
    (he : Filter.Tendsto e l (nhds 0)) (hp : Filter.Tendsto p l (nhds 0)) :
    Filter.Tendsto Φ l (nhds 0) := by
  have hsum : Filter.Tendsto (fun i => 3 * e i + 3 * p i) l (nhds 0) := by
    have := (he.const_mul 3).add (hp.const_mul 3)
    simpa using this
  exact squeeze_zero hΦ0 hΦ hsum

/-! ### `RHM.State` との橋渡し -/

/-- 状態の辺集合を `Finset (Finset (Fin n))` として見る。 -/
def stateEdges {n r d : ℕ} (h : RHM.State n r d) : Finset (Finset (Fin n)) :=
  h.val.map ⟨Subtype.val, Subtype.val_injective⟩

/-- 状態の各頂点の次数は `d`（`IsSeating.degree` に `q := d` で渡す）。 -/
theorem stateEdges_degree {n r d : ℕ} (h : RHM.State n r d) (v : Fin n) :
    #((stateEdges h).filter fun e => v ∈ e) = d := by
  refine Eq.trans ?_ (h.2 v)
  unfold stateEdges
  rw [filter_map, card_map]
  rfl

/-- 状態ごとの `Δ = max_{|I|=r-1} Y_I`。19 の疎側評価の `Δ`。 -/
def stateDelta {n r d : ℕ} (h : RHM.State n r d) : ℕ := maxCodeg (stateEdges h) (r - 1)

/-- 状態の標準座席（存在辺と、その中の選択頂点）。札ラベル付きの座席型は 10/12 が与える。 -/
def StateSeat {n r d : ℕ} (h : RHM.State n r d) :=
  {s : RHM.Edge n r × Fin n // s.1 ∈ h.val ∧ s.2 ∈ s.1.val}

instance {n r d : ℕ} (h : RHM.State n r d) : Fintype (StateSeat h) := by
  unfold StateSeat; infer_instance

instance {n r d : ℕ} (h : RHM.State n r d) : DecidableEq (StateSeat h) := by
  unfold StateSeat; infer_instance

/-- 標準座席は `IsSeating`（`k = r-1`、`q = d`）。 -/
theorem stateSeat_isSeating {n r d : ℕ} (h : RHM.State n r d) :
    IsSeating (stateEdges h) (r - 1) d (fun s : StateSeat h => s.1.2)
      (fun s => s.1.1.val.erase s.1.2) where
  card_Q s := by rw [card_erase_of_mem s.2.2, s.1.1.2]
  input s := by
    refine ⟨not_mem_erase _ _, ?_⟩
    rw [insert_erase s.2.2]
    exact mem_map_of_mem _ s.2.1
  inj s t hβ hQ := by
    apply Subtype.ext
    have he : s.1.1.val = t.1.1.val := by
      rw [← insert_erase s.2.2, ← insert_erase t.2.2, hQ, hβ]
    exact Prod.ext (Subtype.ext he) hβ
  degree v := (stateEdges_degree h v).le

end
end RHM.Parts.P23S1

namespace RHM.Parts.P23S1
open Finset P12S1 Seats
open scoped Matrix.L2OpNorm
noncomputable section

variable {n r d k : ℕ}

/-- When one vertex is missing, completions and containing edges are in bijection. -/
theorem codeg_eq_edgeCount (x : State n r d) (I : Finset (Fin n)) (hi : I.card + 1 = r) :
    codeg (stateEdges x) I = P17S1.edgeCount (P17S1.edgeSets x) I := by
  unfold codeg P17S1.edgeCount
  refine card_bij (fun v _ => insert v I) ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2.2, subset_insert _ _⟩
  · intro v hv w hw eq
    change insert v I = insert w I at eq
    have m : v ∈ insert w I := eq ▸ mem_insert_self v I
    exact (mem_insert.mp m).resolve_right (mem_filter.mp hv).2.1
  · intro e he
    obtain ⟨m,sub⟩ := mem_filter.mp he
    have hc : (e \ I).card = 1 := by
      rw [card_sdiff sub,P17S1.edgeSets_card x e m]
      omega
    obtain ⟨v,ev⟩ := card_eq_one.mp hc
    have vi := (mem_sdiff.mp (show v ∈ e \ I by rw [ev]; simp)).2
    have eq : insert v I = e := by
      simpa [ev] using sdiff_union_of_subset sub
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,vi,by rw [eq]; exact m⟩,eq⟩

variable (s : Parameters)

theorem density_le_one : s.p ≤ 1 := by
  have hq : s.q ≤ s.D := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hc : (s.r-1).factorial * s.q ≤ s.n^(s.r-1) := by
    refine (Nat.mul_le_mul_left _ hq).trans ?_
    unfold Parameters.D
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  unfold Parameters.p
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast hc

section Labels
variable (z : SimpleArr n d k r)

def residual (i : Seat k r) := (blockVerts z.val i.1).erase (label z i)

theorem label_mem (i : Seat k r) : label z i ∈ blockVerts z.val i.1 :=
  mem_blockVerts_iff.mpr ⟨i.2,rfl⟩

theorem labeled_seating :
    IsSeating (stateEdges (family z.val z.property)) (r-1) d (label z) (residual z) where
  card_Q i := by rw [residual,card_erase_of_mem (label_mem z i),card_blockVerts z.property]
  input i := by
    refine ⟨not_mem_erase _ _,?_⟩
    rw [residual,insert_erase (label_mem z i)]
    exact mem_map_of_mem _ (show blockEdge z.val z.property i.1 ∈
      (family z.val z.property).val from mem_family_iff.mpr ⟨i.1,rfl⟩)
  inj := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hv he
    have eq : b = c := by
      apply z.property.2
      calc
        _ = insert (label z (b,i)) (residual z (b,i)) := (insert_erase (label_mem z _)).symm
        _ = insert (label z (c,j)) (residual z (c,j)) := by rw [he,hv]
        _ = _ := insert_erase (label_mem z _)
    subst c
    exact Prod.ext rfl (z.property.1 b hv)
  degree v := (stateEdges_degree _ v).le

theorem seat_count (x : SimpleArr n d k r) : Fintype.card (Seat k r) = n*d := by
  simpa [Token] using (Fintype.card_congr x.val).symm
end Labels


/-- Occupancy tests on the actual labeled seats. -/
def seatF (z : SimpleArr s.n s.d k s.r) :=
  Fmat (stateEdges (family z.val z.property)) s.p (label z) (residual z)

def seatG (z : SimpleArr s.n s.d k s.r) (R : Finset (Fin s.n)) :=
  Gmat (stateEdges (family z.val z.property)) s.p (label z) R

def phi (z : SimpleArr s.n s.d k s.r) : ℝ := ‖seatF s z‖ / s.N
def gamma (z : SimpleArr s.n s.d k s.r) : ℝ :=
  (⨆ R : {R : Finset (Fin s.n) // R.card + 1 = s.r-1}, ‖seatG s z R.val‖) / s.N

def traceTest (z : SimpleArr s.n s.d k s.r) : ℝ :=
  (‖seatF s z‖ + ⨆ R : {R : Finset (Fin s.n) // R.card + 1 = s.r-1},
    ‖seatG s z R.val‖) / s.N

theorem traceTest_eq (z : SimpleArr s.n s.d k s.r) : traceTest s z = phi s z + gamma s z :=
  add_div _ _ _

end
end RHM.Parts.P23S1
