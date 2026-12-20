import RHM.Observables
import RHM.Parts.P20S2
import RHM.Drift
import RHM.Parts.P21S1

/-!
# RHM-21-2：固定根の単射平均に辺数帰納を適用する

main.tex（7f61b43）L299-309（現 HEAD b152399 では L320-330）。式 (pattern)

  W max_roots |T_G - p^{|G|}| = o(1)

の辺数帰納を有限不等式として実装する。パターンの観測量 `T H x a`（辺集合 `H`、
状態 `x`、根 `a`）は引数で受け取り、次を示す。

* `sum_erase_centered`：積の微分則の主項 `Σ_{e∈G} (T_G − p T_{G−e})` の中心化表示。
* `pattern_dr`：漸化式 `L T_G = κ Σ_e (T_G − p T_{G−e}) + error`（κ = r(1−p)）と真部分パターンの
  最大偏差から、`RHM.Drift.weighted_maximum_finite` の仮定 `dr` を `±(T_G − p^{|G|})` について得る。
* `pattern_step`：一段分。`κ|G| W R_G ≤ κ p Σ_e W R_{G−e} + W ε + (余剰項)`。
* `recursion_bound`・`pattern_bound`：空積 `T_∅ = 1` を基底とする辺数帰納。`W R_H ≤ |H| η / κ`。
* `tendsto_of_pattern_bound`：`η_n → 0`、`κ_n ≥ κ₀ > 0` なら `W R_H → 0`。
* `absent_wavg_le`：欠辺条件を 21-1 の包除で存在辺パターンに帰着。

後半では一辺の誤差から漸化式を導き、固定根の単射平均に適用する。
最大は各状態の内側（根について）で取り、その後に重み付き期待値 `wavg` を取る。
-/

namespace RHM.Parts.P21S2

open Finset Real Filter RHM.Drift

/-! ## 代数：積の微分則の主項の中心化 -/

section Algebra
variable {E : Type*} [DecidableEq E]

/-- `Σ_{e∈G} (T G − p T (G−e)) = |G| (T G − p^{|G|}) − p Σ_{e∈G} (T (G−e) − p^{|G−e|})`。 -/
theorem sum_erase_centered (G : Finset E) (T : Finset E → ℝ) (p : ℝ) :
    ∑ e ∈ G, (T G - p * T (G.erase e)) =
      (G.card : ℝ) * (T G - p ^ G.card) -
        p * ∑ e ∈ G, (T (G.erase e) - p ^ (G.erase e).card) := by
  have h : ∀ e ∈ G, T G - p * T (G.erase e) =
      (T G - p ^ G.card) - p * (T (G.erase e) - p ^ (G.erase e).card) := by
    intro e he
    have hc : G.card = (G.erase e).card + 1 := (card_erase_add_one he).symm
    rw [hc, pow_succ]; ring
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]

end Algebra

/-! ## 重み付き期待値と根についての最大 -/

section Weighted
variable {X : Type*} [Fintype X]

/-- 原稿の `W`：重み `μ v²` で正規化した期待値（`weighted_maximum_finite` の左辺の形）。 -/
noncomputable def wavg (μ v f : X → ℝ) : ℝ :=
  (∑ x, μ x * v x ^ 2 * f x) / ∑ x, μ x * v x ^ 2

theorem wavg_linear {E : Type*} (μ v : X → ℝ) (s : Finset E) (f : E → X → ℝ)
    (g : X → ℝ) (k : ℝ) :
    wavg μ v (fun x => k * ∑ e ∈ s, f e x + g x) =
      k * ∑ e ∈ s, wavg μ v (f e) + wavg μ v g := by
  unfold wavg
  rw [← sum_div, mul_div_assoc', ← add_div]
  congr 1
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
  ring

theorem wavg_mono (μ v f g : X → ℝ) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) (h : ∀ x, f x ≤ g x) :
    wavg μ v f ≤ wavg μ v g := by
  unfold wavg
  apply div_le_div_of_nonneg_right _ hpos.le
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (mul_nonneg (hm x) (sq_nonneg _))

theorem wavg_sum {E : Type*} (μ v : X → ℝ) (s : Finset E) (f : E → X → ℝ) :
    wavg μ v (fun x => ∑ e ∈ s, f e x) = ∑ e ∈ s, wavg μ v (f e) := by
  have h := wavg_linear μ v s f (fun _ => 0) 1
  simp only [one_mul, add_zero] at h
  rw [h]
  simp [wavg]

theorem wavg_const_zero (μ v : X → ℝ) : wavg μ v (fun _ => 0) = 0 := by
  simp [wavg]

variable {E ρ : Type*} [DecidableEq E] [Fintype ρ] [Nonempty ρ]

/-- 根についての最大偏差 `R_H(x) = max_a |T H x a − p^{|H|}|`。 -/
noncomputable def devMax (T : Finset E → X → ρ → ℝ) (p : ℝ) (H : Finset E) (x : X) : ℝ :=
  univ.sup' univ_nonempty (fun a => |T H x a - p ^ H.card|)

omit [Fintype X] [DecidableEq E] in
theorem le_devMax (T : Finset E → X → ρ → ℝ) (p : ℝ) (H : Finset E) (x : X) (a : ρ) :
    |T H x a - p ^ H.card| ≤ devMax T p H x :=
  le_sup' (fun a => |T H x a - p ^ H.card|) (mem_univ a)

omit [Fintype X] [DecidableEq E] in
theorem devMax_nonneg (T : Finset E → X → ρ → ℝ) (p : ℝ) (H : Finset E) (x : X) :
    0 ≤ devMax T p H x :=
  (abs_nonneg _).trans (le_devMax T p H x (Classical.arbitrary ρ))

omit [Fintype X] [DecidableEq E] in
/-- 空パターン（空積 `T_∅ = 1`）の偏差は 0。 -/
theorem devMax_empty (T : Finset E → X → ρ → ℝ) (p : ℝ)
    (hbase : ∀ x a, T ∅ x a = 1) (x : X) : devMax T p ∅ x = 0 := by
  refine le_antisymm ?_ (devMax_nonneg T p ∅ x)
  unfold devMax
  refine sup'_le _ _ fun a _ => ?_
  simp [hbase]

/-- 符号 `±1`。 -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- 最大補題に渡す観測量 `±(T_G − p^{|G|})`、添字は（根, 符号）。 -/
noncomputable def signedDev (T : Finset E → X → ρ → ℝ) (p : ℝ) (G : Finset E)
    (x : X) (i : ρ × Bool) : ℝ :=
  sgn i.2 * (T G x i.1 - p ^ G.card)

omit [Fintype X] [DecidableEq E] in
theorem signedDev_le (T : Finset E → X → ρ → ℝ) (p : ℝ) (G : Finset E) (x : X)
    (i : ρ × Bool) : signedDev T p G x i ≤ devMax T p G x := by
  refine le_trans ?_ (le_devMax T p G x i.1)
  unfold signedDev sgn
  split_ifs
  · have := le_abs_self (T G x i.1 - p ^ G.card); linarith
  · have := neg_le_abs (T G x i.1 - p ^ G.card); linarith

omit [Fintype X] [DecidableEq E] in
theorem signedDev_attains (T : Finset E → X → ρ → ℝ) (p : ℝ) (G : Finset E) (x : X) :
    ∃ i, signedDev T p G x i = devMax T p G x := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := ρ))
    (fun a => |T G x a - p ^ G.card|)
  refine ⟨(a, decide (0 ≤ T G x a - p ^ G.card)), ?_⟩
  unfold devMax signedDev sgn
  rw [ha]
  by_cases h : 0 ≤ T G x a - p ^ G.card
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.mp h)]

omit [Fintype X] [DecidableEq E] [Fintype ρ] [Nonempty ρ] in
theorem abs_signedDev_sub (T : Finset E → X → ρ → ℝ) (p : ℝ) (G : Finset E)
    (x y : X) (i : ρ × Bool) :
    |signedDev T p G x i - signedDev T p G y i| = |T G x i.1 - T G y i.1| := by
  unfold signedDev sgn
  split_ifs
  · congr 1; ring
  · rw [← abs_neg]; congr 1; ring

end Weighted

/-! ## 一段の漸化式から最大補題の仮定へ -/

section Step
variable {X E ρ : Type*} [Fintype X] [DecidableEq E] [Fintype ρ] [Nonempty ρ]

omit [DecidableEq E] [Fintype ρ] [Nonempty ρ] in
theorem gen_signedDev (c : RHM.Kernel X) (T : Finset E → X → ρ → ℝ) (p : ℝ)
    (G : Finset E) (x : X) (i : ρ × Bool) :
    gen c (fun y => signedDev T p G y i) x = sgn i.2 * gen c (fun y => T G y i.1) x := by
  unfold gen signedDev
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

omit [Fintype ρ] [Nonempty ρ] in
/-- 原稿 L325 の漸化式 `L T_G = κ Σ_e (T_G − p T_{G−e}) + error`（`|error| ≤ ε`）と
真部分パターンの偏差の上界 `Rsub e` から、`±(T_G − p^{|G|})` が
`weighted_maximum_finite` の仮定 `dr` を `b = C = κ|G|`、`B = κ p Σ_e Rsub e + ε` で満たす。 -/
theorem pattern_dr (c : RHM.Kernel X) (T : Finset E → X → ρ → ℝ) (G : Finset E)
    (p κ ε R : ℝ) (hκ : 0 ≤ κ) (hp : 0 ≤ p) (x : X) (Rsub : E → ℝ)
    (hsub : ∀ e ∈ G, ∀ a, |T (G.erase e) x a - p ^ (G.erase e).card| ≤ Rsub e)
    (hrec : ∀ a, |gen c (fun y => T G y a) x -
        κ * ∑ e ∈ G, (T G x a - p * T (G.erase e) x a)| ≤ ε)
    (i : ρ × Bool) :
    κ * G.card * R - κ * G.card * (R - signedDev T p G x i) -
        (κ * p * ∑ e ∈ G, Rsub e + ε) ≤
      gen c (fun y => signedDev T p G y i) x := by
  rw [gen_signedDev]
  obtain ⟨a, b⟩ := i
  have hid := sum_erase_centered G (fun H => T H x a) p
  simp only at hid
  set S := ∑ e ∈ G, (T (G.erase e) x a - p ^ (G.erase e).card) with hSdef
  have hS : |S| ≤ ∑ e ∈ G, Rsub e :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => hsub e he a)
  have hkp : 0 ≤ κ * p := mul_nonneg hκ hp
  have h1 := mul_le_mul_of_nonneg_left ((le_abs_self S).trans hS) hkp
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs S).trans hS) hkp
  have hr := abs_le.mp (hrec a)
  rw [hid] at hr
  unfold signedDev sgn
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    nlinarith [hr.1, hr.2]

/-- 一段：`κ|G| W R_G ≤ κ p Σ_e W R_{G−e} + W ε + Γ/l + κ|G| log(2|roots|)/l + cost`。
`Γ = (Σ μ v L_r v)/(Σ μ v²)` はエネルギー項（原稿 Lemma drift の E_* L_t W/(NW) ≤ J 等）。 -/
theorem pattern_step (μ v ε : X → ℝ) (c r : RHM.Kernel X) (T : Finset E → X → ρ → ℝ)
    (G : Finset E) (p κ l δ V D : ℝ) (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hl : 0 < l) (hd : 0 ≤ δ)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x * r x y = μ y * r y x)
    (hc : ∀ x y, r x y ≤ c x y)
    (hstep : ∀ x a y, 0 < c x y → |T G x a - T G y a| ≤ δ)
    (hv : ∀ x a, ∑ y, c x y * |T G x a - T G y a| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y - r x y) ≤ D)
    (hε : ∀ x, 0 ≤ ε x)
    (hrec : ∀ x, v x ≠ 0 → ∀ a, |gen c (fun y => T G y a) x -
        κ * ∑ e ∈ G, (T G x a - p * T (G.erase e) x a)| ≤ ε x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) :
    κ * G.card * wavg μ v (devMax T p G) ≤
      κ * p * ∑ e ∈ G, wavg μ v (devMax T p (G.erase e)) + wavg μ v ε +
        ((∑ x, μ x * v x * gen r v x) / ∑ x, μ x * v x ^ 2) / l +
        κ * G.card * (log (2 * Fintype.card ρ) / l) + cost l δ V D := by
  let B : X → ℝ := fun x => κ * p * ∑ e ∈ G, devMax T p (G.erase e) x + ε x
  have hB : ∀ x, 0 ≤ B x := fun x =>
    add_nonneg (mul_nonneg (mul_nonneg hκ hp)
      (sum_nonneg fun e _ => devMax_nonneg T p _ x)) (hε x)
  have main := weighted_maximum_finite μ v (devMax T p G) B c r (signedDev T p G)
    l δ V D (κ * G.card) (κ * G.card) hl hd hm hr rev hc
    (fun x i y hxy => by rw [abs_signedDev_sub]; exact hstep x i.1 y hxy)
    (fun x i => by simp_rw [abs_signedDev_sub]; exact hv x i.1) hD
    (fun x i => signedDev_le T p G x i) (fun x => signedDev_attains T p G x)
    (fun x hx i => pattern_dr c T G p κ (ε x) (devMax T p G x) hκ hp x
      (fun e => devMax T p (G.erase e) x)
      (fun e _ a => le_devMax T p (G.erase e) x a) (hrec x hx) i)
    _ rfl hpos
  have hcard : (Fintype.card (ρ × Bool) : ℝ) = 2 * Fintype.card ρ := by
    simp [Fintype.card_prod, Fintype.card_bool]; ring
  have hmax : max (κ * G.card) 0 = κ * G.card := max_eq_left (by positivity)
  rw [hcard, hmax] at main
  have hBabs : (∑ x, μ x * v x ^ 2 * |B x|) / ∑ x, μ x * v x ^ 2 =
      κ * p * ∑ e ∈ G, wavg μ v (devMax T p (G.erase e)) + wavg μ v ε := by
    rw [← wavg_linear]
    unfold wavg
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [abs_of_nonneg (hB x)]
  rw [hBabs] at main
  exact main

end Step

/-! ## 辺数帰納 -/

section Induction
variable {E : Type*} [DecidableEq E]

/-- 抽象的な辺数帰納。`f ∅ ≤ 0` と各非空 `H ⊆ G` での
`κ|H| f H ≤ κ p Σ_{e∈H} f (H−e) + η` から `f H ≤ |H| η / κ`。 -/
theorem recursion_bound (G : Finset E) (f : Finset E → ℝ) (κ p η : ℝ)
    (hκ : 0 < κ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (h0 : f ∅ ≤ 0)
    (hstep : ∀ H ⊆ G, H.Nonempty →
      κ * H.card * f H ≤ κ * p * ∑ e ∈ H, f (H.erase e) + η) :
    ∀ H ⊆ G, f H ≤ H.card * η / κ := by
  suffices h : ∀ k : ℕ, ∀ H ⊆ G, H.card = k → f H ≤ k * η / κ by
    exact fun H hH => h H.card H hH rfl
  intro k
  induction k with
  | zero =>
    intro H _ hk
    rw [card_eq_zero.mp hk]; simpa using h0
  | succ k ih =>
    intro H hH hk
    have hne : H.Nonempty := card_pos.mp (by omega)
    have hs := hstep H hH hne
    have hsub : ∑ e ∈ H, f (H.erase e) ≤ ∑ _e ∈ H, (k * η / κ) :=
      sum_le_sum fun e he => ih _ ((erase_subset e H).trans hH)
        (by rw [card_erase_of_mem he, hk]; rfl)
    rw [sum_const, nsmul_eq_mul, hk] at hsub
    rw [hk] at hs
    push_cast at hs hsub ⊢
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : 0 < κ * ((k : ℝ) + 1) := by positivity
    rw [div_eq_mul_inv]
    rw [← mul_le_mul_left hpos]
    have e1 : κ * (↑k + 1) * ((↑k + 1) * η * κ⁻¹) = (↑k + 1) * (↑k + 1) * η := by
      field_simp; ring
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left hsub (mul_nonneg hκ.le hp0)
    have e2 : κ * p * ((↑k + 1) * (↑k * η / κ)) = p * ((↑k + 1) * ↑k * η) := by
      field_simp; ring
    rw [e2] at h3
    have h4 : p * ((↑k + 1) * ↑k * η) ≤ (↑k + 1) * ↑k * η :=
      mul_le_of_le_one_left (by positivity) hp1
    nlinarith

variable {X ρ : Type*} [Fintype X] [Fintype ρ] [Nonempty ρ]

/-- 式 (pattern) の有限版。空積 `T_∅ = 1` を基底とし、各非空 `H ⊆ G` で
漸化式（誤差 `ε H`）・一歩変化 `δ`・総変化 `V`・削除 `D` を仮定すると、
`W max_roots |T_H − p^{|H|}| ≤ |H| η / κ`。`η` は全 `H` 共通の余剰項の上界。 -/
theorem pattern_bound (μ v : X → ℝ) (ε : Finset E → X → ℝ) (c r : RHM.Kernel X)
    (T : Finset E → X → ρ → ℝ) (G : Finset E) (p κ l δ V D η : ℝ)
    (hκ : 0 < κ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 < l) (hd : 0 ≤ δ) (hη : 0 ≤ η)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x * r x y = μ y * r y x)
    (hc : ∀ x y, r x y ≤ c x y)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y - r x y) ≤ D)
    (hpos : 0 < ∑ x, μ x * v x ^ 2)
    (hbase : ∀ x a, T ∅ x a = 1)
    (hstep : ∀ H ⊆ G, H.Nonempty → ∀ x a y, 0 < c x y → |T H x a - T H y a| ≤ δ)
    (hv : ∀ H ⊆ G, H.Nonempty → ∀ x a, ∑ y, c x y * |T H x a - T H y a| ≤ V)
    (hε : ∀ H x, 0 ≤ ε H x)
    (hrec : ∀ H ⊆ G, H.Nonempty → ∀ x, v x ≠ 0 → ∀ a,
      |gen c (fun y => T H y a) x - κ * ∑ e ∈ H, (T H x a - p * T (H.erase e) x a)|
        ≤ ε H x)
    (hηbound : ∀ H ⊆ G, H.Nonempty →
      wavg μ v (ε H) + ((∑ x, μ x * v x * gen r v x) / ∑ x, μ x * v x ^ 2) / l +
        κ * G.card * (log (2 * Fintype.card ρ) / l) + cost l δ V D ≤ η) :
    ∀ H ⊆ G, wavg μ v (devMax T p H) ≤ H.card * η / κ := by
  refine recursion_bound G (fun H => wavg μ v (devMax T p H)) κ p η hκ hp0 hp1 hη ?_ ?_
  · simp only
    rw [show devMax T p ∅ = fun _ => 0 from funext (devMax_empty T p hbase),
      wavg_const_zero]
  · intro H hH hne
    have s := pattern_step μ v (ε H) c r T H p κ l δ V D hκ.le hp0 hl hd hm hr rev hc
      (hstep H hH hne) (hv H hH hne) hD (hε H) (hrec H hH hne) hpos
    have hlog : 0 ≤ log (2 * Fintype.card ρ) / l := by
      apply div_nonneg _ hl.le
      apply log_nonneg
      have : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
      linarith
    have hcard : κ * H.card * (log (2 * Fintype.card ρ) / l) ≤
        κ * G.card * (log (2 * Fintype.card ρ) / l) := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hH) hκ.le
    have := hηbound H hH hne
    simp only
    linarith

end Induction

/-! ## 漸近形 -/

/-- 有限評価 `0 ≤ a_n ≤ k η_n / κ_n`、`κ_n ≥ κ₀ > 0`、`η_n → 0` から `a_n → 0`。
具体化では `κ_n = r(1−p_n) ≥ r/2`（p ≤ 1/2）。 -/
theorem tendsto_of_pattern_bound (a η κ : ℕ → ℝ) (k κ₀ : ℝ) (hk : 0 ≤ k) (hκ₀ : 0 < κ₀)
    (hκ : ∀ᶠ n in atTop, κ₀ ≤ κ n)
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ k * η n / κ n)
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (nhds 0)) :
    Tendsto a atTop (nhds 0) := by
  have hb : Tendsto (fun n => k * η n / κ₀) atTop (nhds 0) := by
    simpa using (hη.const_mul k).div_const κ₀
  refine squeeze_zero' (ha.mono fun _ h => h.1) ?_ hb
  filter_upwards [ha, hκ, hη0] with n h1 h2 h3
  refine h1.2.trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg hk h3) hκ₀ h2

/-! ## 欠辺条件（21-1 の包除） -/

section Absent
variable {X E ρ : Type*} [Fintype X] [DecidableEq E] [Fintype ρ] [Nonempty ρ]

/-- 欠辺条件付きテスト `T_{P,A} = Σ_{S⊆A} (−1)^{|S|} T_{P∪S}` の根の最大偏差の期待値は
存在辺パターン `P ∪ S` の最大偏差の期待値の和で抑えられる。予測は `p^{|P|}(1−p)^{|A|}`。 -/
theorem absent_wavg_le (μ v : X → ℝ) (T : Finset E → X → ρ → ℝ) (p : ℝ)
    {P A : Finset E} (hPA : Disjoint P A) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) :
    wavg μ v (fun x => univ.sup' univ_nonempty (fun a =>
        |∑ S ∈ A.powerset, (-1 : ℝ) ^ S.card * T (P ∪ S) x a -
          p ^ P.card * (1 - p) ^ A.card|)) ≤
      ∑ S ∈ A.powerset, wavg μ v (devMax T p (P ∪ S)) := by
  rw [← wavg_sum]
  refine wavg_mono μ v _ _ hm hpos fun x => sup'_le _ _ fun a _ => ?_
  refine (RHM.Parts.P21S1.abs_alt_sum_sub_pred_le hPA (fun H => T H x a) p).trans ?_
  exact sum_le_sum fun S _ => le_devMax T p (P ∪ S) x a

/-- 単射平均で書いた形：`T H x a = Σ_{i∈I a} w a i ∏_{e∈H} X x a i e` のとき、
欠辺指標積の平均の最大偏差の期待値。 -/
theorem absent_weighted_wavg_le {ι : Type*} (μ v : X → ℝ) (I : ρ → Finset ι)
    (w : ρ → ι → ℝ) (Xi : X → ρ → ι → E → ℝ) (p : ℝ)
    {P A : Finset E} (hPA : Disjoint P A) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) :
    wavg μ v (fun x => univ.sup' univ_nonempty (fun a =>
        |∑ i ∈ I a, w a i * ((∏ e ∈ P, Xi x a i e) * ∏ e ∈ A, (1 - Xi x a i e)) -
          p ^ P.card * (1 - p) ^ A.card|)) ≤
      ∑ S ∈ A.powerset, wavg μ v
        (devMax (fun H x a => ∑ i ∈ I a, w a i * ∏ e ∈ H, Xi x a i e) p (P ∪ S)) := by
  have h := absent_wavg_le μ v (fun H x a => ∑ i ∈ I a, w a i * ∏ e ∈ H, Xi x a i e)
    p hPA hm hpos
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext x
  congr 1
  funext a
  rw [RHM.Parts.P21S1.weighted_present_absent (I a) (w a) (Xi x a) hPA]

end Absent

end RHM.Parts.P21S2

namespace RHM.Parts.P21S2
open Finset P12S1 P12S2 P16S2 Seats Observables P20S2 Drift Classical
noncomputable section
variable {n r q k : ℕ} {E : Type} [DecidableEq E]
local notation "X" => State n r q
local notation "Z" => SimpleArr n q k r

def indicatorProduct (e : E → Edge n r) (G : Finset E) (x : X) :=
  ∏ i ∈ G, ind (e i) x

omit [DecidableEq E] in
lemma product_test (e : E → Edge n r) (G : Finset E) (x : X) :
    indicatorProduct e G x = if ∀ i ∈ G, e i ∈ x.val then 1 else 0 := by
  split
  · next h => exact prod_eq_one fun i hi => if_pos (h i hi)
  next h =>
    push_neg at h
    obtain ⟨i,hi,hu⟩ := h
    exact prod_eq_zero hi (if_neg hu)

omit [DecidableEq E] in
lemma prod_unit (e : E → Edge n r) (G : Finset E) (x : X) :
    |indicatorProduct e G x| ≤ 1 := by rw [product_test]; split <;> norm_num

omit [DecidableEq E] in
lemma prod_gradient (e : E → Edge n r) (G : Finset E) (z : Z) (t : Sym2 (Seat k r)) :
    |gradient (indicatorProduct e G) t z| ≤ ∑ i ∈ G, |gradient (ind (e i)) t z| := by
  simp_rw [gradient_abs]
  let x := family z.1 z.2
  let y := after z t
  by_cases h : ∀ i ∈ G, ind (e i) x = ind (e i) y
  · have a : indicatorProduct e G x = indicatorProduct e G y := prod_congr rfl h
    rw [a,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  push_neg at h
  obtain ⟨i,hi,hu⟩ := h
  have u : |ind (e i) x - ind (e i) y| = 1 := by
    unfold ind at *
    split_ifs at * <;> simp_all
  refine le_trans ?_ (single_le_sum (fun j _ => abs_nonneg (ind (e j) x - ind (e j) y)) hi)
  rw [u,product_test,product_test]
  split_ifs <;> norm_num

def pairCost (n r : ℕ) := ((r:ℝ)*r+r)/n

omit [DecidableEq E] in
lemma cross_bound (z : Z) (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q)
    (B : Edge n r) (e : E → Edge n r) (G : Finset E) (hd : ∀ i ∈ G, B ≠ e i) :
    |∑ t, gradient (ind B) t z * gradient (indicatorProduct e G) t z| / ((n:ℝ)*q) ≤
      G.card * pairCost n r := by
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun t _ =>
    show |gradient (ind B) t z * gradient (indicatorProduct e G) t z| ≤
      ∑ i ∈ G, |gradient (ind B) t z * gradient (ind (e i)) t z| by
        simp only [abs_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_left (prod_gradient e G z t) (abs_nonneg _))
  rw [sum_comm] at h
  refine (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ n*(q:ℝ))).trans ?_
  rw [sum_div]
  have aux (i : E) (hi : i ∈ G) :
      (∑ t, |gradient (ind B) t z * gradient (ind (e i)) t z|) / ((n:ℝ)*q) ≤
        pairCost n r := by
    refine (div_le_div_of_nonneg_right (simultaneous z B _ (hd i hi) hr)
      (by positivity : (0:ℝ) ≤ n*(q:ℝ))).trans ?_
    unfold pairCost
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a : (1:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a
      (sq_nonneg (r:ℝ))) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum aux

def mainTerm (p κ : ℝ) (e : E → Edge n r) (G : Finset E) (x : X) :=
  κ * ∑ i ∈ G, (indicatorProduct e G x - p * indicatorProduct e (G.erase i) x)

lemma insert_product (e : E → Edge n r) {i : E} {G : Finset E} (hi : i ∉ G) :
    (indicatorProduct e (insert i G) : X → ℝ) =
      fun x => ind (e i) x * indicatorProduct e G x := by
  funext x
  exact prod_insert hi

lemma insert_main (p κ : ℝ) (e : E → Edge n r) {i : E} {G : Finset E} (hi : i ∉ G)
    (x : X) : mainTerm p κ e (insert i G) x =
      ind (e i) x * mainTerm p κ e G x +
      indicatorProduct e G x * (κ * (ind (e i) x - p)) := by
  unfold mainTerm
  rw [sum_insert hi,erase_insert hi,insert_product e hi]
  have h : (∑ j ∈ G, (ind (e i) x * indicatorProduct e G x -
      p * indicatorProduct e ((insert i G).erase j) x)) =
      ind (e i) x * ∑ j ∈ G, (indicatorProduct e G x - p * indicatorProduct e (G.erase j) x) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [erase_insert_of_ne (show i ≠ j from fun a => hi (a.symm ▸ hj)),
      insert_product e (show i ∉ G.erase j from fun a => hi (mem_of_mem_erase a))]
    ring
  rw [h]
  ring

def loss (n r m : ℕ) (ε : ℝ) := m * ε + (m:ℝ)^2 * pairCost n r

theorem product_drift (z : Z) (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q)
    (p κ ε : ℝ) (e : E → Edge n r) (G : Finset E)
    (hd : Set.InjOn e G)
    (he : ∀ i ∈ G, |L (ind (e i)) z / ((n:ℝ)*q) -
      κ * (ind (e i) (family z.1 z.2) - p)| ≤ ε) :
    |L (indicatorProduct e G) z / ((n:ℝ)*q) -
      mainTerm p κ e G (family z.1 z.2)| ≤ loss n r G.card ε := by
  induction G using Finset.induction_on with
  | empty => simp [mainTerm,indicatorProduct,loss,L,gradient,grad]
  | @insert i G hi ih =>
    let x := family z.1 z.2
    have a := ih (hd.mono (coe_subset.mpr (subset_insert _ _)))
      (fun j hj => he j (mem_insert_of_mem hj))
    have u := he i (mem_insert_self _ _)
    have c := cross_bound z hr hn hq (e i) e G (fun j hj eq =>
      hi ((hd (mem_insert_self _ _) (mem_insert_of_mem hj) eq).symm ▸ hj))
    rw [← abs_of_nonneg (show 0 ≤ (n:ℝ)*q by positivity),← abs_div] at c
    have aux {b t d : ℝ} (b1 : |b| ≤ 1) (a : |t| ≤ d) : |b*t| ≤ d := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans a
    have b1 : |ind (e i) x| ≤ 1 := by unfold ind; split <;> norm_num
    have b := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (aux b1 a) (aux (prod_unit e G x) u))) c)
    rw [insert_main _ _ _ hi,insert_product _ hi,product]
    refine (le_of_eq (congrArg abs ?_)).trans (b.trans ?_)
    · unfold x; ring
    · rw [card_insert_of_not_mem hi]
      unfold loss
      push_cast
      have hcost : 0 ≤ pairCost n r := by unfold pairCost; positivity
      nlinarith [mul_nonneg (Nat.cast_nonneg G.card : (0:ℝ) ≤ G.card) hcost]

variable {ι α ρ : Type} [Fintype ι] [Fintype α]
  (e : ρ → (ι ↪ α) → E → Edge n r)

/-- Roots choose a labelling of the available vertices. The injection
space is unchanged on deleting any edge, including the last incident edge. -/
def density (G : Finset E) (x : X) (a : ρ) :=
  mean fun u => indicatorProduct (e a u) G x

omit [DecidableEq E] in
lemma density_empty [Nonempty (ι ↪ α)] (x : X) (a : ρ) :
    density e ∅ x a = 1 := by simp [density,indicatorProduct,mean_const]

omit [DecidableEq E] in
lemma density_test (G : Finset E) (a : ρ) :
    (fun x : X => density e G x a) =
      avg (fun i : G => fun u => e a u i.val) (fun _ f => ∀ i, f i) := by
  funext x
  unfold density avg
  congr 1
  funext u
  simp [product_test,score,Subtype.forall]

omit [DecidableEq E] in
theorem density_changes (z : Z) (G : Finset E) (a : ρ) (label : α ↪ Fin n)
    (hn : 0 < n) (large : n ≤ 2 * Fintype.card α)
    (free : ∀ i ∈ G, ∃ j : ι, ∀ u, label (u j) ∈ (e a u i).val) :
    (∀ t, |gradient (fun x => density e G x a) t z| ≤ 8 * (G.card:ℝ) * r / n) ∧
    (∑ t, |gradient (fun x => density e G x a) t z|) ≤
      G.card * (2 * (r:ℝ) * (n * (q:ℝ))) := by
  rw [density_test]
  constructor
  · simpa only [Fintype.card_coe] using P16S2.one_step z
      (fun i : G => fun u => e a u i.val) (fun _ f => ∀ i, f i) label hn large
      (fun i => free i.val i.property)
  · simpa only [Fintype.card_coe] using P16S2.total_change z
      (fun i : G => fun u => e a u i.val) (fun _ f => ∀ i, f i)

theorem density_drift [Nonempty (ι ↪ α)] (z : Z) (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q)
    (p κ ε : ℝ) (G : Finset E) (a : ρ) (hd : ∀ u, Set.InjOn (e a u) G)
    (he : ∀ u, ∀ i ∈ G, |L (ind (e a u i)) z / ((n:ℝ)*q) -
      κ * (ind (e a u i) (family z.1 z.2) - p)| ≤ ε) :
    |L (fun x => density e G x a) z / ((n:ℝ)*q) -
      κ * ∑ i ∈ G, (density e G (family z.1 z.2) a -
        p * density e (G.erase i) (family z.1 z.2) a)| ≤ loss n r G.card ε := by
  have t := (abs_mean_le _).trans (mean_le_mean fun u =>
    product_drift z hr hn hq p κ ε (e a u) G (hd u) (he u))
  rw [mean_const,mean_sub] at t
  have g (t : Sym2 (Seat k r)) :
      gradient (fun x => density e G x a) t z =
      mean (fun u => gradient (indicatorProduct (e a u) G) t z) := by
    by_cases ht : Active t z
    · simp only [gradient,grad,ht,if_true,density,mean_sub]
    simp [gradient,grad,ht,mean_const]
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) ?_ ?_))) t
  · unfold L
    simp_rw [g]
    unfold mean
    rw [← sum_div,← sum_div,sum_comm,div_div,div_div,mul_comm]
  · unfold mainTerm
    rw [mean_const_mul]
    congr 1
    have swap (f : (ι ↪ α) → E → ℝ) :
        mean (fun u => ∑ i ∈ G, f u i) = ∑ i ∈ G, mean (fun u => f u i) := by
      unfold mean
      rw [sum_comm,sum_div]
    rw [swap]
    simp only [mean_sub,mean_const_mul,density]

variable [Fintype ρ] [Nonempty ρ] [Nonempty (ι ↪ α)]
  {H : Type} [Fintype H]

def estimate (n r m roots : ℕ) (l K D ε : ℝ) :=
  loss n r m ε + K/l + (r:ℝ)*m*(Real.log (2*(roots:ℝ))/l) +
    cost l (8*(m:ℝ)*r/n) (m*(2*(r:ℝ))) D

lemma loss_mono {i j : ℕ} (h : i ≤ j) {ε : ℝ} (he : 0 ≤ ε) :
    loss n r i ε ≤ loss n r j ε := by
  have hcost : 0 ≤ pairCost n r := by unfold pairCost; positivity
  unfold loss
  gcongr

lemma loss_mean (μ v ε : H → ℝ) (m : ℕ) (hp : 0 < ∑ i, μ i * v i ^ 2) :
    wavg μ v (fun i => loss n r m (ε i)) = loss n r m (wavg μ v ε) := by
  unfold wavg loss
  simp_rw [mul_add,mul_left_comm (μ _ * _ ^ 2) (m:ℝ)]
  rw [sum_add_distrib,← mul_sum,← sum_mul,add_div,mul_div_assoc]
  congr 1
  field_simp

/- The common error for all subpatterns uses the size of the original pattern.
The signed root maximum is taken before applying the seat law. -/
set_option maxHeartbeats 1500000 in
theorem injective_bound (G : Finset E) (hr : 2 ≤ r) (hn : 0 < n) (hq : 0 < q)
    (label : ρ → α ↪ Fin n) (large : n ≤ 2 * Fintype.card α)
    (free : ∀ a i, i ∈ G → ∃ j : ι, ∀ u, label a (u j) ∈ (e a u i).val)
    (simple : ∀ a u, Set.InjOn (e a u) G)
    (p l K D : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/2) (hl : 0 < l)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (v : Z → H → ℝ) (B : Z → H → Sym2 (Seat k r) → Prop)
    (sub : ∀ z h t, B z h t → Active t z)
    (rev : ∀ z h t, B z h t → B (act t z) h t)
    (del : ∀ z h, v z h ≠ 0 →
      ((univ.filter fun t => Active t z ∧ ¬ B z h t).card : ℝ) / ((n:ℝ)*q) ≤ D)
    (hm : 0 < Observables.mass v) (en : Observables.energy ((n:ℝ)*q) B v ≤ K)
    (ε : Z → ℝ) (he : ∀ z, 0 ≤ ε z)
    (edge : ∀ z : Z, ∀ a u, ∀ i ∈ G, |L (ind (e a u i)) z / ((n:ℝ)*q) -
      (r*(1-p)) * (ind (e a u i) (family z.1 z.2) - p)| ≤ ε z) :
    ∀ J ⊆ G, law v (fun z => devMax (density e) p J (family z.1 z.2)) ≤
      J.card * estimate n r G.card (Fintype.card ρ) l K D (law v ε) / (r*(1-p)) := by
  let N := (n:ℝ)*q
  have hnq : 0 < N := by unfold N; positivity
  let μ := fun _ : Z × H => 1 / (Fintype.card Z : ℝ)
  let u := fun z : Z × H => v z.1 z.2
  let c : Kernel (Z × H) := rate jump full N
  let d := rate jump (keep B) N
  let T := fun J (z : Z × H) => density e J (family z.1.1 z.1.2)
  have mu (z : Z × H) : 0 ≤ μ z := by unfold μ; positivity
  have hsub : ∀ t z, keep B t z → full t z := fun t z => sub z.1 z.2 t
  have m : ∑ z, μ z*u z^2 = Observables.mass v := sum_mean (fun z h => v z h^2)
  have pos : 0 < ∑ z, μ z*u z^2 := by rw [m]; exact hm
  have avgEq (F : Z → ℝ) : wavg μ u (fun z => F z.1) = law v F := by
    rw [wavg,m,law]
    simp only [μ,u,mul_assoc]
    exact congrArg (· / Observables.mass v) (sum_mean (fun z h => v z h^2*F z))
  have heq : (∑ z, μ z*u z*gen d u z) / (∑ z, μ z*u z^2) = Observables.energy N B v := by
    have eq (z : Z × H) : gen d u z =
        L_t (fun y t => B y z.2 t) (fun y => v y z.2) z.1 / N := rate_gen _ _ _ _ _
    rw [m]
    simp only [μ,u,eq,← mul_div_assoc,← sum_div]
    unfold Observables.energy mean
    simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum]
    ring
  have ep : 0 ≤ law v ε := by
    rw [← avgEq]
    exact div_nonneg (sum_nonneg fun z _ => mul_nonneg
      (mul_nonneg (mu z) (sq_nonneg _)) (he _)) pos.le
  have hlog : 0 ≤ Real.log (2*(Fintype.card ρ:ℝ))/l := by
    have a : (1:ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
    exact div_nonneg (Real.log_nonneg (by linarith)) hl.le
  have η : 0 ≤ estimate n r G.card (Fintype.card ρ) l K D (law v ε) := by
    unfold estimate loss pairCost cost
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)) (by positivity)
  have ch (J : Finset E) (h : J ⊆ G) (z : Z × H) (a : ρ) :=
    density_changes e z.1 J a (label a) hn large (fun i hi => free a i (h hi))
  intro J hJ
  rw [← avgEq]
  change wavg μ u (devMax T p J) ≤ _
  refine pattern_bound μ u (fun _ z => loss n r G.card (ε z.1)) c d T G p (r*(1-p))
    l (8*G.card*r/n) (G.card*(2*r)) D _ (by have : 0 < r := by omega
                                            exact mul_pos (by positivity) (by linarith))
    hp (by linarith) hl (by positivity) η mu
    (fun z y => sum_nonneg fun t _ => by split <;> positivity)
    (fun z y => congrArg (μ z * ·) (rate_symm jump _ N (keep_rev B sub rev) z y))
    (rate_mono jump full N _ hsub hnq) ?_ pos (fun z a => density_empty e _ a)
    ?_ ?_ (fun _ z => by have := he z.1; unfold loss pairCost; positivity) ?_ ?_ J hJ
  · intro z hz
    unfold c d
    rw [rate_loss _ _ _ _ hsub]
    exact del z.1 z.2 hz
  · intro I h _ z a y hy
    obtain ⟨t,ht,rfl⟩ := rate_step _ _ _ _ _ hy
    have b := (ch I h z a).1 t
    rw [gradient,grad,if_pos (show Active t z.1 from ht)] at b
    refine b.trans ?_
    gcongr
  · intro I h _ z a
    unfold c
    rw [rate_sum,div_le_iff₀ hnq]
    have b := (ch I h z a).2
    refine le_trans (le_of_eq ?_) (b.trans ?_)
    · refine sum_congr rfl fun t _ => ?_
      by_cases ht : Active t z.1 <;> simp [full,T,jump,gradient,grad,ht]
    · unfold N
      rw [mul_assoc (G.card:ℝ) (2*(r:ℝ))]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)
  · intro I h _ z _ a
    unfold c
    rw [rate_gen]
    exact (density_drift e z.1 hr hn hq p _ _ I a
      (fun w => (simple a w).mono (coe_subset.mpr h))
      (fun w i hi => edge z.1 a w i (h hi))).trans (loss_mono (card_le_card h) (he _))
  · intro I h _
    rw [loss_mean μ u (fun z => ε z.1) _ pos,avgEq ε,heq]
    unfold estimate
    have t : (r:ℝ)*(1-p) ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
    exact add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right en hl.le))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)) hlog)) le_rfl

end
end RHM.Parts.P21S2

namespace RHM.Parts.P21S2
open Filter Real Drift

theorem estimate_zero (r m : ℕ) (K D : ℝ) (roots : ℕ → ℕ) (ε : ℕ → ℝ)
    (c d : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hρ : ∀ᶠ n : ℕ in atTop, 1 ≤ roots n ∧ (roots n:ℝ) ≤ c*(n:ℝ)^d)
    (he : ∀ᶠ n in atTop, 0 ≤ ε n) (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n : ℕ => estimate n r m (roots n) (√n) K D (ε n)) atTop (nhds 0) := by
  have hpair : Tendsto (fun n => pairCost n r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => loss n r m (ε n)) atTop (nhds 0) := by
    simpa only [loss,mul_zero,add_zero] using
      (hε.const_mul (m:ℝ)).add (hpair.const_mul ((m:ℝ)^2))
  refine weighted_maximum_tendsto _ _ (fun n => 2*roots n)
    1 K (r*(m:ℝ)) (8*(m:ℝ)*r) (m*(2*(r:ℝ))) D (2*c) d one_pos (by positivity) ?_ ht ?_
  · filter_upwards [hρ] with n h
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact ⟨by omega,mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩
  filter_upwards [hρ,he] with n u v
  simp only [estimate,Nat.cast_mul,Nat.cast_ofNat,one_mul,le_refl,and_true]
  have hl : 0 ≤ log (2*(roots n:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ roots n := by exact_mod_cast u.1
    linarith)
  unfold loss pairCost cost
  positivity

/-- Numerical conclusion for the root maximum of any fixed subpattern. -/
theorem injective_limit (r m j : ℕ) (hr : 2 ≤ r) (K D : ℝ)
    (roots : ℕ → ℕ) (ε p Y : ℕ → ℝ)
    (c d : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hρ : ∀ᶠ n : ℕ in atTop, 1 ≤ roots n ∧ (roots n:ℝ) ≤ c*(n:ℝ)^d)
    (he : ∀ᶠ n in atTop, 0 ≤ ε n) (hε : Tendsto ε atTop (nhds 0))
    (hp : ∀ᶠ n in atTop, p n ≤ 1/2)
    (h : ∀ᶠ n in atTop, 0 ≤ Y n ∧ Y n ≤
      j * estimate n r m (roots n) (√n) K D (ε n) / (r*(1-p n))) :
    Tendsto Y atTop (nhds 0) := by
  refine tendsto_of_pattern_bound Y _ (fun n => r*(1-p n)) j 1 (Nat.cast_nonneg _)
    one_pos ?_ h ?_ (estimate_zero r m K D roots ε c d hc hK hD hρ he hε)
  · filter_upwards [hp] with n u
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  filter_upwards [hρ,he] with n u v
  have hl : 0 ≤ log (2*(roots n:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ roots n := by exact_mod_cast u.1
    linarith)
  unfold estimate loss pairCost cost
  positivity

end RHM.Parts.P21S2

namespace RHM.Parts.P21S2
open Finset P12S1 P17S1 P17S2 Codegree Observables Seats Classical
noncomputable section
variable (s : Parameters) {k : ℕ}
local notation "X" => State s.n s.r s.d
local notation "A" => Fin s.n

lemma full_indicator (x : X) (e : Edge s.n s.r) : C s.r e.val x = ind e x := by
  have eq : (edgeSets x).filter (fun u => e.val ⊆ u) =
      (edgeSets x).filter (fun u => u = e.val) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun ⟨hu,hs⟩ => ⟨hu,(eq_of_subset_of_card_le hs
      (by rw [edgeSets_card x u hu,e.property])).symm⟩,
      fun ⟨hu,he⟩ => ⟨hu,he ▸ Subset.rfl⟩⟩
  simp [C,Y,edgeCount,eq,filter_eq',Codegree.edge_mem,ind]
  split <;> simp

lemma unweighted_row (x : X) (e : Edge s.n s.r) (i : A) (hi : i ∈ e.val)
    (hr : 2 ≤ s.r) (hn : 0 < s.n) (hs : s.r ≤ s.n) :
    (∑ j ∈ univ \ e.val, (C s.r e.val x - C s.r (insert j (e.val.erase i)) x)) / s.n =
      C s.r e.val x - C (s.r-1) (e.val.erase i) x -
        ((s.r-1:ℕ):ℝ) / s.n * C s.r e.val x := by
  let J := e.val.erase i
  let f := fun j => C s.r e.val x - C s.r (insert j J) x
  have hc : J.card = s.r-1 := by rw [card_erase_of_mem hi,e.property]
  have eq : ∑ j ∈ univ \ e.val, f j = ∑ j ∈ univ \ J, f j := by
    refine sum_subset (sdiff_subset_sdiff (Subset.refl _) (erase_subset i _)) ?_
    intro j hj h
    have hj' : j ∈ e.val := by simpa using h
    have ji : j = i := by
      by_contra hne
      exact (mem_sdiff.mp hj).2 (mem_erase.mpr ⟨hne,hj'⟩)
    simp [f,ji,J,insert_erase hi]
  have hu : ∑ j ∈ univ \ J, C s.r (insert j J) x = Y J x := by
    simp only [C,Y,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,pow_zero,
      div_one,one_mul,← Nat.cast_sum,state_sum_edgeCount_insert,hc,
      show s.r-(s.r-1) = 1 by omega]
  change (∑ j ∈ univ \ e.val, f j) / (s.n:ℝ) = _
  rw [eq]
  unfold f
  rw [sum_sub_distrib,hu,sum_const,nsmul_eq_mul,card_sdiff (subset_univ _),
    card_univ,Fintype.card_fin,hc,Nat.cast_sub (by omega)]
  have u : C (s.r-1) J x = Y J x / s.n := by
    rw [C,show s.r-(s.r-1) = 1 by omega]
    simp [div_eq_mul_inv,mul_comm]
  change _ = C s.r e.val x - C (s.r-1) J x - _ * _
  rw [u]
  field_simp
  ring

/-- Pointwise interface to 19 and 20. The diagonal of w is never tested. -/
theorem single_edge (z : SimpleArr s.n s.d k s.r) (e : Edge s.n s.r)
    (hr : 2 ≤ s.r) (hs : s.r ≤ s.n) (hA : 0 < s.A)
    (hp : 0 ≤ s.p) (hp1 : s.p ≤ 1) (R B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ i j, i ≠ j → |w s (family z.1 z.2) i j - (1-s.p)| ≤ B)
    (hc : ∀ I : Finset A, I.card = s.r-1 →
      |C (s.r-1) I (family z.1 z.2) - s.p| ≤ R) :
    |L (ind e) z / s.N - s.r*(1-s.p)*(ind e (family z.1 z.2) - s.p)| ≤
      s.r * (B + (R + ((s.r-1:ℕ):ℝ)/s.n)) := by
  let x := family z.1 z.2
  let J := univ \ e.val
  let D := fun (i j : A) => C s.r e.val x - C s.r (insert j (e.val.erase i)) x
  let F := fun i => (∑ j ∈ J, w s x i j * D i j) / (s.n:ℝ)
  have hn : 0 < s.n := by omega
  have hrow (i : A) (hi : i ∈ e.val) :
      |F i - (1-s.p)*(C s.r e.val x - s.p)| ≤ B + (R + ((s.r-1:ℕ):ℝ)/s.n) := by
    let t := (∑ j ∈ J, D i j) / (s.n:ℝ)
    have first : |F i - (1-s.p)*t| ≤ B := by
      unfold F t
      rw [← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg s.n : (0:ℝ) ≤ _),
        div_le_iff₀ (by positivity),mul_sum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have u (j : A) (hj : j ∈ J) : |w s x i j * D i j - (1-s.p)*D i j| ≤ B := by
        have hji := (mem_sdiff.mp hj).2
        let f : Edge s.n s.r := ⟨insert j (e.val.erase i),by
          rw [card_insert_of_not_mem (fun a => hji (mem_of_mem_erase a)),card_erase_add_one hi,
            e.property]⟩
        have hd : |D i j| ≤ 1 := by
          change |C s.r e.val x - C s.r f.val x| ≤ _
          rw [full_indicator,full_indicator]
          unfold ind
          split_ifs <;> norm_num
        rw [← sub_mul,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans
          (hw i j (fun h => hji (h ▸ hi)))
      refine (sum_le_sum u).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show J.card ≤ s.n by simpa using card_le_univ J)) hB
    have second : |(1-s.p)*t - (1-s.p)*(C s.r e.val x - s.p)| ≤ R + ((s.r-1:ℕ):ℝ)/s.n := by
      rw [← mul_sub,abs_mul]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (by
        rw [abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith)) ?_
      have eq : t - (C s.r e.val x - s.p) =
          -(C (s.r-1) (e.val.erase i) x - s.p) -
            ((s.r-1:ℕ):ℝ)/s.n * C s.r e.val x := by
        unfold t D J
        rw [unweighted_row s x e i hi hr hn hs]
        ring
      rw [eq]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg]
        exact hc _ (by rw [card_erase_of_mem hi,e.property])
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((s.r-1:ℕ):ℝ)/s.n),full_indicator]
        exact mul_le_of_le_one_right (by positivity) (by unfold ind; split <;> norm_num)
    exact (abs_sub_le _ _ _).trans (add_le_add first second)
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hrow)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,e.property,← mul_assoc] at h
  rw [show (ind e : X → ℝ) = C s.r e.val from funext fun y => (full_indicator s y e).symm,
    seat_codegree_drift s hA]
  exact h

end
end RHM.Parts.P21S2
