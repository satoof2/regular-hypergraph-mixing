import RHM.Observables
import RHM.Parts.P20S2
import RHM.Parts.P20S1
import RHM.Vertex
import RHM.Parts.P16S1
import Mathlib.Tactic

/-!
# RHM-20-4: finite estimates for the three correlation observables

This file isolates the algebraic part of the global, row, and signed-entry
drift estimates. The state-dependent drift and free-coordinate estimates are
parameters; see the 20-4 report for the remaining geometric input.
-/

namespace RHM.Parts.P20S4

open Finset P20S2

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Jensen's inequality for the square of a finite uniform mean. -/
theorem sq_mean_le_mean_sq (f : ι → ℝ) :
    mean f ^ 2 ≤ mean (fun i => f i ^ 2) := by
  have hv : 0 ≤ variance f := by
    unfold variance inner mean
    exact div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  rw [variance_eq] at hv
  linarith

/-- A weighted incoming term is at most the square root of the row square mean. -/
theorem abs_weighted_mean_le_sqrt (w f : ι → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    |mean (fun i => w i * f i)| ≤ Real.sqrt (mean (fun i => f i ^ 2)) := by
  have hsq : 0 ≤ mean (fun i => f i ^ 2) := by
    unfold mean
    exact div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hpoint : ∀ i, (w i * f i) ^ 2 ≤ f i ^ 2 := by
    intro i
    have hwi : (w i) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw i))
        (by positivity : 0 ≤ 1 + |w i|), sq_abs (w i)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hwi) (sq_nonneg (f i))]
  have hmean := (sq_mean_le_mean_sq (fun i => w i * f i)).trans
    (mean_le_mean hpoint)
  have hsqrt := Real.sq_sqrt hsq
  have hsqrt0 := Real.sqrt_nonneg (mean (fun i => f i ^ 2))
  nlinarith [sq_abs (mean (fun i => w i * f i))]

/-- The row estimate used for each incoming entry of `KB` and `BK`. -/
theorem incoming_le_sqrt_max {B : ι → ι → ℝ} {M : ℝ}
    (hM : ∀ i, mean (fun j => B i j ^ 2) ≤ M)
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) (i : ι) :
    |mean (fun j => w j * B i j)| ≤ Real.sqrt M := by
  have hsq : 0 ≤ mean (fun j => B i j ^ 2) := by
    unfold mean
    exact div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hM0 : 0 ≤ M := le_trans hsq (hM i)
  exact (abs_weighted_mean_le_sqrt w (B i) hw).trans
    (Real.sqrt_le_sqrt (hM i))

/-- The Gram diagonal is independent of the state when the link indicator
has fixed mean `p`. This is the exact diagonal input for the global and row
drift corrections. -/
theorem gram_indicator_diag {α : Type*} [Fintype α] [Nonempty α]
    (X : ι → α → ℝ) (p : ℝ)
    (hX : ∀ i a, X i a = 0 ∨ X i a = 1)
    (hmean : ∀ i, mean (X i) = p) (i : ι) :
    gram (fun j a => X j a - p) i i = p * (1 - p) := by
  have hpoint : ∀ a, (X i a - p) * (X i a - p) =
      (1 - 2 * p) * X i a + p ^ 2 := by
    intro a
    rcases hX i a with h | h <;> rw [h] <;> ring
  simp only [gram, hpoint, mean_add, mean_const_mul, mean_const, hmean]
  ring

/-- The exact state-level diagonal identity in the paper's normalization. -/
theorem state_corrB_diag {n r q : ℕ} (h : RHM.State n r q) (i : Fin n) :
    P20S1.corrB (P17S1.edgeSets h) r
      ((r - 1).factorial * q / (n : ℝ) ^ (r - 1)) i i =
      ((r - 1).factorial * q / (n : ℝ) ^ (r - 1)) *
        (1 - (r - 1).factorial * q / (n : ℝ) ^ (r - 1)) := by
  letI : Nonempty (Fin n) := ⟨i⟩
  let p : ℝ := (r - 1).factorial * q / (n : ℝ) ^ (r - 1)
  have hX : ∀ j (a : Fin (r - 1) → Fin n),
      P20S1.linkInd (P17S1.edgeSets h) j a = 0 ∨
        P20S1.linkInd (P17S1.edgeSets h) j a = 1 := by
    intro j a
    unfold P20S1.linkInd
    split_ifs <;> simp
  have hm : ∀ j, mean (fun a : Fin (r - 1) → Fin n =>
      P20S1.linkInd (P17S1.edgeSets h) j a) = p := by
    intro j
    rw [P20S1.mean_linkInd (P17S1.edgeSets_card h) j,
      P17S1.edgeSets_degree]
    simp only [Fintype.card_fin, Nat.cast_mul]
    rfl
  have hd := gram_indicator_diag
    (fun j (a : Fin (r - 1) → Fin n) => P20S1.linkInd (P17S1.edgeSets h) j a)
    p hX hm i
  simpa only [P20S1.corrB, gram, p] using hd

/-- The concrete vertex operator has a nonnegative row quadratic form.
This discharges the `hright` premise of `row_drift_lower`. -/
theorem state_right_action_nonneg (s : Parameters) (x : State s.n s.r s.d)
    (B : Fin s.n → Fin s.n → ℝ) (i : Fin s.n) :
    0 ≤ mean (fun j => B i j * rightAct (Codegree.K s x) B i j) := by
  have hsym := Vertex.w_symm s x
  have hform := Parts.P18S2.inner_vertexOp_eq (Codegree.w s x) (B i) hsym
  have hnonneg : 0 ≤ inner (B i) (Parts.P18S2.vertexOp (Codegree.w s x) (B i)) := by
    rw [hform]
    exact div_nonneg (sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (by unfold Codegree.w; positivity) (sq_nonneg _)) (by positivity)
  have hK : Codegree.K s x (B i) = Parts.P18S2.vertexOp (Codegree.w s x) (B i) := by
    funext j
    simp only [Codegree.K, Parts.P18S2.vertexOp, Fintype.card_fin]
  simpa only [rightAct, inner, hK] using hnonneg

/-- The uniform mean over ordered pairs equals an iterated mean. -/
theorem mean_pair (F : ι → ι → ℝ) :
    mean (fun z : ι × ι => F z.1 z.2) =
      mean (fun i => mean (F i)) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_div, div_div]

/-- The left incoming quadratic term is controlled by the global square mean.
The first row of `B` and all weights only need to lie in `[-1,1]`. -/
theorem incoming_cross_le_sqrt (B w : ι → ι → ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) (hw : ∀ i j, |w i j| ≤ 1) (i : ι) :
    |mean (fun j => B i j * mean (fun l => w i l * B l j))| ≤
      Real.sqrt (sqMean B) := by
  let f : (ι × ι) → ℝ := fun z => B z.1 z.2
  let v : (ι × ι) → ℝ := fun z => B i z.2 * w i z.1
  have hv : ∀ z, |v z| ≤ 1 := by
    rintro ⟨l,j⟩
    dsimp [v]
    rw [abs_mul]
    exact (mul_le_mul (hB i j) (hw i l) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have heq : mean (fun z : ι × ι => v z * f z) =
      mean (fun j => B i j * mean (fun l => w i l * B l j)) := by
    calc
      _ = mean (fun l => mean (fun j => (B i j * w i l) * B l j)) := by
        exact mean_pair (fun l j => (B i j * w i l) * B l j)
      _ = mean (fun j => mean (fun l => (B i j * w i l) * B l j)) := mean_comm _
      _ = _ := by
        apply congrArg mean
        funext j
        rw [← mean_const_mul]
        congr 1
        funext l
        ring
  have hsq : mean (fun z : ι × ι => f z ^ 2) = sqMean B := by
    exact mean_pair (fun l j => B l j ^ 2)
  rw [← heq, ← hsq]
  exact abs_weighted_mean_le_sqrt v f hv

/-- Decomposition of the left vertex action into a row coefficient and an
incoming average. -/
theorem leftAct_vertexOp (B w : ι → ι → ℝ) (i j : ι) :
    leftAct (Parts.P18S2.vertexOp w) B i j =
      mean (w i) * B i j - mean (fun l => w i l * B l j) := by
  simp only [leftAct, Parts.P18S2.vertexOp, mean, mul_sub, sum_sub_distrib,
    ← sum_mul, ← sum_div]
  ring

/-- The row-level left action contributes its row coefficient up to `√V`. -/
theorem left_action_lower (B w : ι → ι → ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) (hw : ∀ i j, |w i j| ≤ 1) (i : ι) :
    mean (w i) * mean (fun j => B i j ^ 2) - Real.sqrt (sqMean B) ≤
      mean (fun j => B i j * leftAct (Parts.P18S2.vertexOp w) B i j) := by
  have hc := incoming_cross_le_sqrt B w hB hw i
  have heq : mean (fun j => B i j * leftAct (Parts.P18S2.vertexOp w) B i j) =
      mean (w i) * mean (fun j => B i j ^ 2) -
        mean (fun j => B i j * mean (fun l => w i l * B l j)) := by
    simp only [leftAct_vertexOp, mul_sub, mean_sub]
    have ht : (fun j => B i j * (mean (w i) * B i j)) =
        (fun j => mean (w i) * B i j ^ 2) := by
      funext j
      ring
    rw [ht, mean_const_mul]
  rw [heq]
  linarith [le_abs_self (mean (fun j => B i j * mean (fun l => w i l * B l j)))]

/-- A Gram entry of vectors bounded by one is itself bounded by one. -/
theorem gram_abs_le_one {α : Type*} [Fintype α] [Nonempty α]
    (Z : ι → α → ℝ) (hZ : ∀ i a, |Z i a| ≤ 1) (i j : ι) :
    |gram Z i j| ≤ 1 := by
  calc
    |gram Z i j| ≤ mean (fun a => |Z i a * Z j a|) := by
      exact abs_mean_le _
    _ ≤ mean (fun _ : α => (1 : ℝ)) := by
      apply mean_le_mean
      intro a
      rw [abs_mul]
      exact (mul_le_mul (hZ i a) (hZ j a) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    _ = 1 := mean_const 1

/-- `w=h/q` lies in `[0,1]` for the actual state chain. -/
theorem state_w_abs_le_one (s : Parameters) (x : State s.n s.r s.d)
    (hq : 0 < s.q) (i j : Fin s.n) : |Codegree.w s x i j| ≤ 1 := by
  have hle : (P17S1.hLink (P17S1.edgeSets x) s.r i j : ℝ) ≤ s.q := by
    exact_mod_cast P17S1.state_hLink_le x i j
  have hq' : (0 : ℝ) < s.q := by exact_mod_cast hq
  rw [abs_of_nonneg (by unfold Codegree.w; positivity)]
  unfold Codegree.w
  exact (div_le_iff₀ hq').mpr (by simpa using hle)

/-- The concrete left action needs only a bound on the entries of `B`.
For a Gram correlation matrix this bound follows from `gram_abs_le_one`. -/
theorem state_left_action_lower (s : Parameters) (x : State s.n s.r s.d)
    (hq : 0 < s.q) (B : Fin s.n → Fin s.n → ℝ)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin s.n) :
    mean (Codegree.w s x i) * mean (fun j => B i j ^ 2) -
        Real.sqrt (sqMean B) ≤
      mean (fun j => B i j * leftAct (Codegree.K s x) B i j) := by
  letI : Nonempty (Fin s.n) := ⟨i⟩
  have hK : Codegree.K s x = Parts.P18S2.vertexOp (Codegree.w s x) := by
    funext u j
    simp only [Codegree.K, Parts.P18S2.vertexOp, Fintype.card_fin]
  rw [hK]
  exact left_action_lower B (Codegree.w s x) hB (state_w_abs_le_one s x hq) i

/-- The paper's correlation entries have absolute value at most one. -/
theorem state_corrB_abs_le_one (s : Parameters) (x : State s.n s.r s.d)
    (hp0 : 0 ≤ s.p) (hp1 : s.p ≤ 1) (i j : Fin s.n) :
    |P20S1.corrB (P17S1.edgeSets x) s.r s.p i j| ≤ 1 := by
  letI : Nonempty (Fin s.n) := ⟨i⟩
  let X : Fin s.n → (Fin (s.r - 1) → Fin s.n) → ℝ :=
    fun k a => P20S1.linkInd (P17S1.edgeSets x) k a
  have hZ : ∀ k a, |X k a - s.p| ≤ 1 := by
    intro k a
    have hX : X k a = 0 ∨ X k a = 1 := by
      dsimp [X, P20S1.linkInd]
      split_ifs <;> simp
    rcases hX with h | h
    · rw [h]
      simpa [abs_of_nonneg hp0] using hp1
    · rw [h, abs_of_nonneg (by linarith : 0 ≤ 1 - s.p)]
      linarith
  have h := gram_abs_le_one (fun k a => X k a - s.p) hZ i j
  simpa only [P20S1.corrB, gram, X] using h

/-- State-level row drift after resolving both vertex actions. The only
remaining row input is the squared-observable drift expansion `hD`. -/
theorem state_row_drift_lower (s : Parameters) (x : State s.n s.r s.d)
    (hq : 0 < s.q) (hp0 : 0 ≤ s.p) (hp1 : s.p ≤ 1) (i : Fin s.n)
    {D E : ℝ}
    (hD : 2 * mean (fun j =>
      P20S1.corrB (P17S1.edgeSets x) s.r s.p i j *
        (rightAct (Codegree.K s x)
          (P20S1.corrB (P17S1.edgeSets x) s.r s.p) i j +
         leftAct (Codegree.K s x)
          (P20S1.corrB (P17S1.edgeSets x) s.r s.p) i j)) - E ≤ D) :
    2 * mean (Codegree.w s x i) *
      mean (fun j => P20S1.corrB (P17S1.edgeSets x) s.r s.p i j ^ 2) -
      (E + 2 * Real.sqrt
        (sqMean (P20S1.corrB (P17S1.edgeSets x) s.r s.p))) ≤ D := by
  let B := P20S1.corrB (P17S1.edgeSets x) s.r s.p
  have hr := state_right_action_nonneg s x B i
  have hl := state_left_action_lower s x hq B
    (state_corrB_abs_le_one s x hp0 hp1) i
  have heq : mean (fun j => B i j *
      (rightAct (Codegree.K s x) B i j + leftAct (Codegree.K s x) B i j)) =
      mean (fun j => B i j * rightAct (Codegree.K s x) B i j) +
      mean (fun j => B i j * leftAct (Codegree.K s x) B i j) := by
    rw [← mean_add]
    congr 1
    funext j
    ring
  change 2 * mean (fun j => B i j *
      (rightAct (Codegree.K s x) B i j + leftAct (Codegree.K s x) B i j)) - E ≤ D at hD
  rw [heq] at hD
  change mean (Codegree.w s x i) * mean (fun j => B i j ^ 2) -
    Real.sqrt (sqMean B) ≤ mean (fun j => B i j * leftAct (Codegree.K s x) B i j) at hl
  change 0 ≤ mean (fun j => B i j * rightAct (Codegree.K s x) B i j) at hr
  change 2 * mean (Codegree.w s x i) * mean (fun j => B i j ^ 2) -
    (E + 2 * Real.sqrt (sqMean B)) ≤ D
  linarith

/-- Each incoming term of the component drift is bounded by the largest
row square mean, with the paper's actual weights and correlation matrix. -/
theorem state_component_incoming_le (s : Parameters) (x : State s.n s.r s.d)
    (hq : 0 < s.q) {M : ℝ}
    (hM : ∀ k, mean (fun l =>
      P20S1.corrB (P17S1.edgeSets x) s.r s.p k l ^ 2) ≤ M)
    (i j : Fin s.n) :
    |mean (fun l => Codegree.w s x i l *
      P20S1.corrB (P17S1.edgeSets x) s.r s.p l j)| ≤ Real.sqrt M := by
  letI : Nonempty (Fin s.n) := ⟨j⟩
  let B := P20S1.corrB (P17S1.edgeSets x) s.r s.p
  have hs : ∀ k l, B k l = B l k := by
    intro k l
    exact gram_symm (fun v (a : Fin (s.r - 1) → Fin s.n) =>
      P20S1.linkInd (P17S1.edgeSets x) v a - s.p) k l
  have hm : ∀ k, mean (fun l => B k l ^ 2) ≤ M := hM
  have hb := incoming_le_sqrt_max hm (Codegree.w s x i)
    (state_w_abs_le_one s x hq i) j
  have heq : (fun l => Codegree.w s x i l * B l j) =
      (fun l => Codegree.w s x i l * B j l) := by
    funext l
    rw [hs l j]
  change |mean (fun l => Codegree.w s x i l * B l j)| ≤ Real.sqrt M
  rw [heq]
  exact hb

/-- The vertex comparison theorem supplies the exact `Poincare` premise of
the global Gram estimate. -/
theorem state_poincare (s : Parameters) (x : State s.n s.r s.d)
    (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1 / 2)
    {η : ℝ} (hη : 0 < η) (hηp : η ≤ s.p)
    (hsize : 8 * ((s.r - 1).factorial : ℝ) ≤
      Vertex.c s.r * η * s.n) :
    Poincare (Codegree.K s x)
      ((Vertex.c s.r / 2) * (Vertex.c s.r / 8) /
        (Vertex.c s.r / 2 + 4)) := by
  intro u
  exact Vertex.poin s x hd hq hr hn hp hη hηp hsize u

/-- The normalized Laplacian commutes with a finite uniform mean. -/
theorem laplacian_mean {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : Kernel Ω) (A : ℝ) (F : Ω → α → ℝ) (x : Ω) :
    laplacian A P (fun y => mean (F y)) x =
      mean (fun a => laplacian A P (fun y => F y a) x) := by
  have hswap : (∑ y, P x y * ((∑ a, F y a) / (Fintype.card α : ℝ))) =
      (∑ a, ∑ y, P x y * F y a) / (Fintype.card α : ℝ) := by
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro y _
    ring
  unfold laplacian applyKernel mean
  rw [hswap]
  simp only [div_eq_mul_inv, sum_sub_distrib, mul_sum, sum_mul]
  rw [← sum_sub_distrib]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  ring

/-- Exact product-rule expansion for a Gram entry. The covariance remainder
is kept as a finite sum so that the simultaneous-change estimate from 16 can
be applied without modifying the one-factor drift. -/
theorem laplacian_gram {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : Kernel Ω) (hrow : ∀ x, ∑ y, P x y = 1) (A : ℝ)
    (Z : Ω → ι → α → ℝ) (x : Ω) (i j : ι) :
    laplacian A P (fun y => gram (Z y) i j) x =
      mean (fun a =>
        Z x i a * laplacian A P (fun y => Z y j a) x +
        Z x j a * laplacian A P (fun y => Z y i a) x -
        A * ∑ y, P x y *
          ((Z x i a - Z y i a) * (Z x j a - Z y j a))) := by
  rw [show (fun y => gram (Z y) i j) =
      (fun y => mean (fun a => Z y i a * Z y j a)) from rfl]
  rw [laplacian_mean]
  congr 1
  funext a
  exact P16S1.laplacian_mul P hrow A (fun y => Z y i a) (fun y => Z y j a) x

/-- Product-rule expansion for the actual chain and actual correlation
matrix. The simultaneous-change term is still an exact finite sum. -/
theorem state_corrB_laplacian (s : Parameters) (z : State s.n s.r s.d)
    (i j : Fin s.n) :
    laplacian s.A (paperKernel s)
      (fun y => P20S1.corrB (P17S1.edgeSets y) s.r s.p i j) z =
      mean (fun a : Fin (s.r - 1) → Fin s.n =>
        let Z := fun (y : State s.n s.r s.d) (v : Fin s.n) =>
          P20S1.linkInd (P17S1.edgeSets y) v a - s.p
        Z z i * laplacian s.A (paperKernel s) (fun y => Z y j) z +
        Z z j * laplacian s.A (paperKernel s) (fun y => Z y i) z -
        s.A * ∑ y, paperKernel s z y *
          ((Z z i - Z y i) * (Z z j - Z y j))) := by
  letI : Nonempty (Fin s.n) := ⟨i⟩
  have hrow : ∀ y, ∑ u, paperKernel s y u = 1 := by
    intro y
    exact proposalKernel_row_sum acceptedMove (1 / (2 * s.A)) y
  have h := laplacian_gram (paperKernel s) hrow s.A
    (fun y v (a : Fin (s.r - 1) → Fin s.n) =>
      P20S1.linkInd (P17S1.edgeSets y) v a - s.p) z i j
  simpa only [P20S1.corrB, gram] using h

/-- The global estimate after the pointwise drift error has been established.
The diagonal contribution belongs in `ε`; it is not inferred from the
off-diagonal correlation identity. -/
theorem global_drift_lower {α : Type*} [Fintype α] [Nonempty α]
    (Z : ι → α → ℝ) {A : (α → ℝ) →ₗ[ℝ] (α → ℝ)}
    (hA : ∀ f, 0 ≤ inner f (A f))
    {K : (ι → ℝ) → (ι → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hK : Poincare K c) (hZ : ∀ i a, |Z i a| ≤ 1)
    (bad : Finset α) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ a, a ∉ bad → |mean (fun j => Z j a)| ≤ R)
    {D ε : ℝ}
    (hD : 2 * mean (fun i => mean (fun j =>
          gram Z i j * (leftAct K (gram Z) i j + rightAct K (gram Z) i j))) +
        4 * mean (fun i => mean (fun j => gram Z i j * opGram Z A i j)) - ε ≤ D) :
    4 * c * sqMean (gram Z) -
      4 * c * (R + (bad.card : ℝ) / Fintype.card α) ^ 2 - ε ≤ D :=
  sqMean_gram_drift_lower Z hA hc hK hZ bad hR0 hR hD

/-- Finite row-square drift from a nonnegative right action and a bounded
left-action contribution. `E` includes the H replacement and diagonal costs. -/
theorem row_drift_lower (B : ι → ι → ℝ) (K : (ι → ℝ) → (ι → ℝ))
    (i : ι) {s D E L : ℝ}
    (hright : 0 ≤ mean (fun j => B i j * rightAct K B i j))
    (hleft : -L ≤ mean (fun j => B i j * leftAct K B i j))
    (hD : 2 * mean (fun j => B i j *
      (s * B i j + rightAct K B i j + leftAct K B i j)) - E ≤ D) :
    2 * s * mean (fun j => B i j ^ 2) - (E + 2 * L) ≤ D := by
  have heq : mean (fun j => B i j *
      (s * B i j + rightAct K B i j + leftAct K B i j)) =
      s * mean (fun j => B i j ^ 2) +
        mean (fun j => B i j * rightAct K B i j) +
        mean (fun j => B i j * leftAct K B i j) := by
    simp only [← mean_add, ← mean_const_mul]
    congr 1; funext j; ring
  rw [heq] at hD
  linarith

/-- Signed component drift after bounding the two incoming terms separately.
This is the form needed for `Bounds.drift` with indices `(i,j,sign)`. -/
theorem signed_entry_drift_lower {b incoming₁ incoming₂ D lam E M σ : ℝ}
    (hσ : |σ| = 1)
    (h₁ : |incoming₁| ≤ Real.sqrt M)
    (h₂ : |incoming₂| ≤ Real.sqrt M)
    (hD : |D - (lam * b - incoming₁ - incoming₂)| ≤ E) :
    lam * (σ * b) - (E + 2 * Real.sqrt M) ≤ σ * D := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hD
  have hσ' : σ = 1 ∨ σ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ
  rcases hσ' with hσ' | hσ'
  · subst σ
    have h₁' : incoming₁ ≤ Real.sqrt M := (le_abs_self _).trans h₁
    have h₂' : incoming₂ ≤ Real.sqrt M := (le_abs_self _).trans h₂
    nlinarith
  · subst σ
    have h₁' : -Real.sqrt M ≤ incoming₁ := neg_le_of_abs_le h₁
    have h₂' : -Real.sqrt M ≤ incoming₂ := neg_le_of_abs_le h₂
    nlinarith

end
end RHM.Parts.P20S4

namespace RHM.Parts.P20S4
open Finset P12S1 P12S2 Seats P17S1 P20S1 P16S2 P20S2 Classical Counts
noncomputable section
variable {n r d k : ℕ}
local notation "X" => State n r d
local notation "T" => Fin (r-1) → Fin n
local notation "Z" => SimpleArr n d k r

def linkDiff (i : Fin n) (x y : X) (a : T) :=
  |linkInd (edgeSets x) i a - linkInd (edgeSets y) i a|

def matchResidual (i : Fin n) (e : Edge n r) (a : T) : ℝ :=
  if i ∈ e.val ∧ univ.image a = e.val.erase i then 1 else 0

lemma residual_sum (i : Fin n) (e : Edge n r) :
    ∑ a, matchResidual i e a ≤ ((r-1).factorial : ℝ) := by
  by_cases hi : i ∈ e.val
  · have hc : (e.val.erase i).card = r-1 := by rw [card_erase_of_mem hi,e.property]
    simp only [matchResidual,hi,true_and,sum_boole,card_tuples_image_eq hc]
    exact le_rfl
  · simp [matchResidual,hi]

lemma linkDiff_eq (x y : X) (i : Fin n) (a : T)
    (h : Function.Injective a ∧ i ∉ univ.image a) (hr : 2 ≤ r) :
    ∃ e : Edge n r, linkDiff i x y a = change x y e ∧ matchResidual i e a = 1 := by
  have hc : (insert i (univ.image a)).card = r := by
    rw [card_insert_of_not_mem h.2,card_image_of_injective _ h.1,card_univ,Fintype.card_fin]
    omega
  let e : Edge n r := ⟨_,hc⟩
  refine ⟨e,?_,by simp [matchResidual,e,erase_insert h.2]⟩
  simp only [linkDiff,linkInd,h.1,h.2,not_false_eq_true,true_and]
  change |(if e.val ∈ edgeSets x then (1:ℝ) else 0) -
    (if e.val ∈ edgeSets y then 1 else 0)| = change x y e
  simp only [Codegree.edge_mem]
  unfold change
  split_ifs <;> norm_num <;> tauto

lemma linkDiff_step {x : X} (p : AcceptedSwitch x) (i : Fin n) (hr : 2 ≤ r) :
    ∑ a, linkDiff i x p.destination a ≤ 4 * ((r-1).factorial : ℝ) := by
  let F := matchResidual (r := r) i
  let b := p.proposal
  have ht (a : T) : linkDiff i x p.destination a ≤
      F b.first a + F b.second a + F b.newFirst a + F b.newSecond a := by
    have hn (e : Edge n r) : 0 ≤ F e a := by unfold F matchResidual; split <;> norm_num
    by_cases h : Function.Injective a ∧ i ∉ univ.image a
    · obtain ⟨e,he,hm⟩ := linkDiff_eq x p.destination i a h hr
      rw [he]
      have hh (f : Edge n r) : hit e f ≤ F f a := by
        unfold hit
        split
        · subst f; exact hm.ge
        · exact hn f
      exact (change_bound p e).trans (add_le_add (add_le_add (add_le_add
        (hh _) (hh _)) (hh _)) (hh _))
    · have hz : linkDiff i x p.destination a = 0 := by
        unfold linkDiff linkInd
        split_ifs <;> first | norm_num; done | tauto
      rw [hz]
      exact add_nonneg (add_nonneg (add_nonneg (hn _) (hn _)) (hn _)) (hn _)
  refine (sum_le_sum fun a _ => ht a).trans ?_
  simp only [sum_add_distrib,F]
  linarith [residual_sum i b.first,residual_sum i b.second,residual_sum i b.newFirst,
    residual_sum i b.newSecond]

lemma linkDiff_total (z : Z) (i : Fin n) (a : T) (hr : 2 ≤ r) :
    ∑ t, linkDiff i (family z.val z.property) (after z t) a ≤
      2 * (r:ℝ) * (n * (d:ℝ)) := by
  by_cases h : Function.Injective a ∧ i ∉ univ.image a
  · have hc : (insert i (univ.image a)).card = r := by
      rw [card_insert_of_not_mem h.2,card_image_of_injective _ h.1,card_univ,Fintype.card_fin]
      omega
    let e : Edge n r := ⟨_,hc⟩
    refine le_trans (sum_le_sum fun t _ => ?_) (total_edge z e)
    simp only [linkDiff,linkInd,h.1,h.2,true_and,change,← Codegree.edge_mem,e]
    split_ifs <;> norm_num <;> tauto
  · push_neg at h
    by_cases ha : Function.Injective a
    · simp [linkDiff,linkInd,ha,h ha]; positivity
    · simp [linkDiff,linkInd,ha]; positivity

def matrixB (p : ℝ) (i j : Fin n) (x : X) := corrB (edgeSets x) r p i j

lemma matrix_diff (x y : X) (i j : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    |matrixB p i j x - matrixB p i j y| ≤
      mean (fun a : T => linkDiff i x y a + linkDiff j x y a) := by
  unfold matrixB corrB
  rw [← mean_sub]
  refine (abs_mean_le _).trans (mean_le_mean fun a => ?_)
  have unit (z : X) (v : Fin n) : |linkInd (edgeSets z) v a - p| ≤ 1 := by
    unfold linkInd
    split <;> rw [abs_le] <;> constructor <;> linarith
  let f := fun (z : X) v => linkInd (edgeSets z) v a
  have eq : (f x i-p)*(f x j-p) - (f y i-p)*(f y j-p) =
      (f x i-f y i)*(f x j-p) + (f x j-f y j)*(f y i-p) := by ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (unit x j)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (unit y i)

theorem matrix_step (z : Z) (i j : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) (t : Sym2 (Seat k r)) :
    |gradient (matrixB p i j) t z| ≤ 8 * ((r-1).factorial : ℝ) / (n:ℝ)^(r-1) := by
  rw [gradient_abs,after]
  split
  next ht =>
    obtain ⟨b,hb,_⟩ := hasProposal z (dest z t) ⟨t,ht,rfl⟩
    rw [← hb]
    refine (matrix_diff _ _ i j hp hu).trans ?_
    rw [mean,card_tuples,Fintype.card_fin,sum_add_distrib]
    exact div_le_div_of_nonneg_right (by linarith [linkDiff_step b i hr, linkDiff_step b j hr]) (by positivity)
  · rw [sub_self,abs_zero]; positivity

theorem matrix_total (z : Z) (i j : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) :
    ∑ t, |gradient (matrixB p i j) t z| ≤ 4 * (r:ℝ) * (n * (d:ℝ)) := by
  letI : Nonempty (Fin n) := ⟨i⟩
  simp_rw [gradient_abs]
  refine (sum_le_sum fun t _ => matrix_diff _ (after z t) i j hp hu).trans ?_
  have h (a : T) : (∑ t, (linkDiff i (family z.val z.property) (after z t) a +
      linkDiff j (family z.val z.property) (after z t) a)) ≤ 4 * (r:ℝ) * (n * (d:ℝ)) := by
    rw [sum_add_distrib]
    linarith [linkDiff_total z i a hr,linkDiff_total z j a hr]
  have hm := mean_le_mean h
  rw [mean_const] at hm
  simp only [mean,← sum_div]
  rw [sum_comm]
  exact hm

def Controlled (z : Z) (f : X → ℝ) (δ C : ℝ) : Prop :=
  (∀ t, |gradient f t z| ≤ δ) ∧ ∑ t, |gradient f t z| ≤ C

variable {I : Type} [Fintype I] [Nonempty I]

lemma controlled_mean (z : Z) (f : I → X → ℝ) {δ C : ℝ}
    (h : ∀ i, Controlled z (f i) δ C) :
    Controlled z (fun x => mean fun i => f i x) δ C := by
  have hd (t : Sym2 (Seat k r)) :
      |gradient (fun x => mean fun i => f i x) t z| ≤
        mean (fun i => |gradient (f i) t z|) := by
    simp_rw [gradient_abs, ← mean_sub]
    exact abs_mean_le _
  constructor
  · intro t
    exact (hd t).trans ((mean_le_mean fun i => (h i).1 t).trans (mean_const _).le)
  · refine (sum_le_sum fun t _ => hd t).trans ?_
    have ht := (mean_le_mean fun i => (h i).2).trans (mean_const _).le
    simp only [mean,← sum_div]
    rw [sum_comm]
    exact ht

def stepSize (n r : ℕ) : ℝ := 8 * ((r-1).factorial : ℝ) / (n:ℝ)^(r-1)

theorem square_control (z : Z) (i j : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) :
    Controlled z (fun x => matrixB p i j x ^ 2) (2 * stepSize n r)
      (2 * (4 * (r:ℝ) * (n * (d:ℝ)))) := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have unit (x : X) : |matrixB p i j x| ≤ 1 := by
    apply gram_abs_le_one (fun u (a : T) => linkInd (edgeSets x) u a - p) _ i j
    intro u a
    dsimp only [linkInd]
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hd (t : Sym2 (Seat k r)) :
      |gradient (fun x => matrixB p i j x ^ 2) t z| ≤ 2 * |gradient (matrixB p i j) t z| := by
    rw [gradient_abs,gradient_abs,sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by linarith [unit (family z.val z.property),unit (after z t)])) (abs_nonneg _)
  constructor
  · exact fun t => (hd t).trans (mul_le_mul_of_nonneg_left (matrix_step z i j hp hu hr t)
      (by norm_num))
  · refine (sum_le_sum fun t _ => hd t).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (matrix_total z i j hp hu hr) (by norm_num)

def rowV (p : ℝ) (i : Fin n) (x : X) := mean fun j => matrixB p i j x ^ 2

theorem row_control [NeZero n] (z : Z) (i : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) :
    Controlled z (rowV p i) (2 * stepSize n r) (2 * (4 * (r:ℝ) * (n * (d:ℝ)))) :=
  controlled_mean z (fun j x => matrixB p i j x ^ 2) fun j => square_control z i j hp hu hr

theorem global_control [NeZero n] (z : Z) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) :
    Controlled z (fun x => sqMean (corrB (edgeSets x) r p)) (2 * stepSize n r)
      (2 * (4 * (r:ℝ) * (n * (d:ℝ)))) :=
  controlled_mean z (rowV p) fun i => row_control z i hp hu hr

def peak (Y : I → X → ℝ) (z : Z) :=
  univ.sup' univ_nonempty (fun i => Y i (family z.val z.property))

theorem bounds_of_control (Y : I → X → ℝ) (err : Z → ℝ) {δ C b c N : ℝ}
    (hn : 0 < N) (ctrl : ∀ z : Z, ∀ i, Controlled z (Y i) δ (C*N))
    (dr : ∀ z : Z, ∀ i, b * peak Y z - c * (peak Y z - Y i (family z.val z.property)) -
      err z ≤ L (Y i) z / N) :
    Observables.Bounds (fun x i => Y i x) (peak Y) err N δ C b c := by
  refine ⟨fun z i => (ctrl z i).1,fun z i => (div_le_iff₀ hn).mpr (ctrl z i).2,
    fun z i => le_sup' (fun j => Y j (family z.val z.property)) (mem_univ i),?_,dr⟩
  intro z
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => Y j (family z.val z.property))
  exact ⟨i,hi.symm⟩

theorem matrix_square_lower (z : Z) (i j : Fin n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) (hn : 0 < n) (hd : 0 < d) :
    let U : X → ℝ := matrixB p i j
    let N := (n:ℝ) * d
    2 * U (family z.val z.property) * (L U z / N) - stepSize n r * (4*r) ≤
      L (fun y => U y ^ 2) z / N := by
  intro U N
  have hN : 0 < N := by unfold N; positivity
  have hv : (∑ t, |gradient U t z|) / N ≤ 4 * r :=
    (div_le_iff₀ hN).mpr (matrix_total z i j hp hu hr)
  have e := Observables.product_error z U U hN
    (by unfold stepSize; positivity : 0 ≤ stepSize n r) (matrix_step z i j hp hu hr) hv
  rw [← abs_of_pos hN,← abs_div] at e
  simp only [sub_div,add_div, mul_div_assoc] at e
  simp only [sq,mul_div_assoc]
  linarith only [(abs_le.mp e).1]

abbrev SignedPair (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≠ ij.2} × Bool

def signedB (p : ℝ) (a : SignedPair n) (x : X) :=
  (if a.2 then (1:ℝ) else -1) * matrixB p a.1.val.1 a.1.val.2 x

theorem signed_control (z : Z) (a : SignedPair n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) :
    Controlled z (signedB p a) (stepSize n r) (4 * (r:ℝ) * (n * (d:ℝ))) := by
  have h (t : Sym2 (Seat k r)) : |gradient (signedB p a) t z| =
      |gradient (matrixB p a.1.val.1 a.1.val.2) t z| := by
    rw [gradient_abs,gradient_abs,signedB,signedB,← mul_sub,abs_mul]
    split <;> simp
  unfold Controlled
  simp_rw [h]
  exact ⟨matrix_step z _ _ hp hu hr,matrix_total z _ _ hp hu hr⟩

lemma seat_mean (z : Z) (F : I → X → ℝ) (N : ℝ) :
    L (fun y => mean fun i => F i y) z / N = mean (fun i => L (F i) z / N) := by
  have e (t : Sym2 (Seat k r)) :
      gradient (fun y => mean fun i => F i y) t z =
      mean (fun i => gradient (F i) t z) := by
    by_cases ht : Active t z
    · simp only [gradient,grad,if_pos ht,mean_sub]
    · simp [gradient,grad,ht,mean]
  unfold L
  simp_rw [e]
  unfold mean
  simp only [← sum_div]
  rw [sum_comm, div_right_comm]

def squareCost (n r : ℕ) (ε D : ℝ) :=
  2 * (ε + D / n) + stepSize n r * (4*r)

theorem row_square_transfer [NeZero n] (z : Z) (i : Fin n) {p ε D : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 2 ≤ r) (hd : 0 < d)
    (he : 0 ≤ ε) (F : Fin n → ℝ)
    (off : ∀ j, i ≠ j → |L (matrixB p i j) z / ((n:ℝ)*d) - F j| ≤ ε)
    (diag : |L (matrixB p i i) z / ((n:ℝ)*d) - F i| ≤ D) :
    2 * mean (fun j => matrixB p i j (family z.val z.property) * F j) -
      squareCost n r ε D ≤ L (rowV p i) z / ((n:ℝ)*d) := by
  let x := family z.val z.property
  let N := (n:ℝ)*d
  have pt (j : Fin n) :
      2 * (matrixB p i j x * F j) -
        (2 * (ε + if i = j then D else 0) + stepSize n r * (4*r)) ≤
        L (fun y => matrixB p i j y ^ 2) z / N := by
    have unit : |matrixB p i j x| ≤ 1 := by
      apply gram_abs_le_one (fun u (a : T) => linkInd (edgeSets x) u a - p) _ i j
      intro u a
      dsimp only [linkInd]
      split <;> rw [abs_le] <;> constructor <;> linarith
    have h : |matrixB p i j x * (L (matrixB p i j) z / N - F j)| ≤
        ε + if i = j then D else 0 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) unit).trans ?_
      split
      · subst j; exact diag.trans (le_add_of_nonneg_left he)
      next hij => rw [add_zero]; exact off j hij
    have hs := matrix_square_lower z i j hp hu hr (NeZero.pos n) hd
    dsimp only [N,x] at *
    linarith only [hs,(abs_le.mp h).1]
  have hm := mean_le_mean pt
  rw [mean_sub,mean_const_mul,mean_add,mean_const_mul,mean_add,mean_const,
    mean_const] at hm
  have hi : mean (fun j => if i = j then D else 0) = D / n := by simp [mean]
  rw [hi] at hm
  unfold rowV
  rw [seat_mean z (fun j y => matrixB p i j y ^ 2)]
  exact hm

theorem global_square_transfer [NeZero n] (z : Z) {p ε D : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 2 ≤ r) (hd : 0 < d)
    (he : 0 ≤ ε) (F : Fin n → Fin n → ℝ)
    (off : ∀ i j, i ≠ j → |L (matrixB p i j) z / ((n:ℝ)*d) - F i j| ≤ ε)
    (diag : ∀ i, |L (matrixB p i i) z / ((n:ℝ)*d) - F i i| ≤ D) :
    2 * mean (fun i => mean (fun j => matrixB p i j (family z.val z.property) * F i j)) -
      squareCost n r ε D ≤ L (fun x => sqMean (corrB (edgeSets x) r p)) z / ((n:ℝ)*d) := by
  have h := mean_le_mean fun i => row_square_transfer z i hp hu hr hd he (F i) (off i) (diag i)
  rw [mean_sub,mean_const_mul,mean_const,← seat_mean z (rowV p)] at h
  exact h

lemma peak_nonneg_signed [Nonempty (SignedPair n)] (z : Z) (p : ℝ) :
    0 ≤ peak (signedB p) z := by
  let a := (Classical.arbitrary (SignedPair n)).1
  have h (b : Bool) : signedB p (a,b) (family z.val z.property) ≤ peak (signedB p) z :=
    le_sup' (fun j => signedB p j (family z.val z.property)) (mem_univ (a,b))
  have h1 := h true
  have h2 := h false
  simp only [signedB,if_true, Bool.false_eq_true,if_false,one_mul,neg_mul] at h1 h2
  linarith

theorem signed_bounds [Nonempty (SignedPair n)] {p c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hr : 2 ≤ r) (hn : 0 < n) (hd : 0 < d)
    (hc : c = 2 * ((r-1 : ℕ) : ℝ) * (1-p))
    (s : Z → Fin n → ℝ) (hs : ∀ z i, 0 ≤ s z i ∧ s z i ≤ 1)
    (err : Z → ℝ)
    (dr : ∀ (z : Z) (i j : Fin n), i ≠ j → ∀ σ : ℝ, |σ| = 1 →
      (s z i + s z j + c) * (σ * matrixB p i j (family z.val z.property)) -
        err z ≤ σ * (L (matrixB p i j) z / ((n:ℝ)*d))) :
    Observables.Bounds (fun x a => signedB p a x) (peak (signedB p)) err
      ((n:ℝ)*d) (stepSize n r) (4*r) 1 (2 + 2 * ((r-1 : ℕ) : ℝ)) := by
  refine bounds_of_control (signedB p) err (by positivity)
    (fun z a => signed_control z a hp (by linarith) hr) ?_
  intro z a
  let i := a.1.val.1
  let j := a.1.val.2
  let σ : ℝ := if a.2 then 1 else -1
  have hσ : |σ| = 1 := by unfold σ; split <;> norm_num
  have h := dr z i j a.1.property σ hσ
  have eq : L (signedB p a) z = σ * L (matrixB p i j) z := by
    unfold L
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : Active t z <;> simp [gradient,grad,ht,signedB,σ,i,j,mul_sub]
  rw [eq,mul_div_assoc]
  have hm : signedB p a (family z.val z.property) ≤ peak (signedB p) z :=
    le_sup' (fun l => signedB p l (family z.val z.property)) (mem_univ a)
  have hr1 : (1:ℝ) ≤ ((r-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r-1)
  have lo : 1 ≤ s z i + s z j + c := by
    rw [hc]; nlinarith [(hs z i).1,(hs z j).1]
  have hi : s z i + s z j + c ≤ 2 + 2 * ((r-1 : ℕ) : ℝ) := by
    rw [hc]; nlinarith [(hs z i).2,(hs z j).2]
  change (s z i + s z j + c) * signedB p a (family z.val z.property) - err z ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_right lo (peak_nonneg_signed z p),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hm)]

theorem row_bounds [NeZero n] {p b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) (hd : 0 < d) (err : Z → ℝ)
    (dr : ∀ (z : Z) i, b * rowV p i (family z.val z.property) - err z ≤
      L (rowV p i) z / ((n:ℝ)*d)) :
    Observables.Bounds (fun x i => rowV p i x) (peak (rowV p)) err
      ((n:ℝ)*d) (2 * stepSize n r) (8*r) b b := by
  have hn := NeZero.pos n
  refine bounds_of_control (rowV p) err (by positivity) ?_ ?_
  · intro z i
    rw [show 8 * (r:ℝ) * (n * (d:ℝ)) = 2 * (4 * r * (n * (d:ℝ))) by ring]
    exact row_control z i hp hu hr
  · intro z i
    linarith only [dr z i]

def globalV (p : ℝ) (x : X) := sqMean (corrB (edgeSets x) r p)

theorem global_bounds [NeZero n] {p b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hr : 2 ≤ r) (hd : 0 < d) (err : Z → ℝ)
    (dr : ∀ z : Z, b * globalV p (family z.val z.property) - err z ≤
      L (globalV p) z / ((n:ℝ)*d)) :
    Observables.Bounds (fun x (_ : Unit) => globalV p x)
      (fun z => globalV p (family z.val z.property)) err
      ((n:ℝ)*d) (2 * stepSize n r) (8*r) b b := by
  have hn := NeZero.pos n
  refine ⟨fun z _ => (global_control z hp hu hr).1,?_,fun _ _ => le_rfl,
    fun _ => ⟨(),rfl⟩,?_⟩
  · intro z _
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)*d)).mpr
    exact (global_control z hp hu hr).2.trans_eq (by ring)
  · intro z _
    simpa only [sub_self,mul_zero,sub_zero] using dr z

end
end RHM.Parts.P20S4

namespace RHM.Parts.P20S4
open Finset P12S1 Seats P17S1 P20S1 P20S2 Codegree
noncomputable section
variable (s : Parameters) {k : ℕ}
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "Z" => SimpleArr s.n s.d k s.r

lemma vertex_abs (x : X) (hq : 0 < s.q) (f : A → ℝ) (u : A)
    {C : ℝ} (h : ∀ v, |f u - f v| ≤ C) : |K s x f u| ≤ C := by
  letI : Nonempty A := ⟨u⟩
  have e : K s x f u = mean (fun v => w s x u v * (f u - f v)) := by
    simp only [K,mean,Fintype.card_fin]
  rw [e]
  refine (abs_mean_le _).trans ((mean_le_mean fun v => ?_).trans (mean_const C).le)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (state_w_abs_le_one s x hq u v)).trans (h v)

def linkZ (x : X) (i : A) (a : T) := linkInd (edgeSets x) i a - s.p

def freeGram (x : X) (i j : A) := mean fun a : T =>
  linkZ s x i a * ∑ b : Fin (s.r-1), K s x
    (fun v => linkZ s x j (Function.update a b v)) (a b)

lemma freeGram_abs (x : X) (hq : 0 < s.q) (hp : s.p ≤ 1) (i j : A) :
    |freeGram s x i j| ≤ ((s.r-1 : ℕ) : ℝ) := by
  letI : Nonempty A := ⟨i⟩
  have hp0 : 0 ≤ s.p := by unfold Parameters.p; positivity
  unfold freeGram
  refine (abs_mean_le _).trans ((mean_le_mean fun a => ?_).trans
    (mean_const (((s.r-1 : ℕ) : ℝ))).le)
  have unit : |linkZ s x i a| ≤ 1 := by
    unfold linkZ linkInd
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) unit).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun b _ => ?_).trans (by simp)
  apply vertex_abs s x hq
  intro v
  dsimp only [linkZ,linkInd]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

def corrAction (x : X) (i j : A) :=
  let B := corrB (edgeSets x) s.r s.p
  leftAct (K s x) B i j + rightAct (K s x) B i j + 2 * freeGram s x i j

theorem diag_action_error (z : Z) (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1) (i : A) :
    |L (matrixB s.p i i) z / ((s.n:ℝ)*s.d) -
      corrAction s (family z.val z.property) i i| ≤ 2 * (s.r:ℝ) + 2 := by
  have eq (x : X) : matrixB s.p i i x = s.p*(1-s.p) := by
    simpa only [matrixB,Parameters.p,hd] using state_corrB_diag x i
  have hz : L (matrixB s.p i i) z = 0 := by simp [L,gradient,P12S2.grad,eq]
  rw [hz,zero_div,zero_sub,abs_neg]
  let x := family z.val z.property
  let B := corrB (edgeSets x) s.r s.p
  have hb : ∀ u v, |B u v| ≤ 1 :=
    state_corrB_abs_le_one s x (by unfold Parameters.p; positivity) hp
  have hl : |leftAct (K s x) B i i| ≤ 2 :=
    vertex_abs s x hq (fun u => B u i) i fun v =>
      (abs_sub _ _).trans (by linarith [hb i i,hb v i])
  have ht : |rightAct (K s x) B i i| ≤ 2 :=
    vertex_abs s x hq (B i) i fun v =>
      (abs_sub _ _).trans (by linarith [hb i i,hb i v])
  have hf := freeGram_abs s x hq hp i i
  rw [Nat.cast_sub (by omega : 1 ≤ s.r),Nat.cast_one] at hf
  change |leftAct (K s x) B i i + rightAct (K s x) B i i + 2 * freeGram s x i i| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (leftAct (K s x) B i i) (rightAct (K s x) B i i)]

end
end RHM.Parts.P20S4

namespace RHM.Parts.P20S4
open P12S1 Seats P17S1 P20S1 P20S2 Codegree
noncomputable section
variable (s : Parameters) [NeZero s.n] {k : ℕ}
local notation "A" => Fin s.n
local notation "Z" => SimpleArr s.n s.d k s.r

theorem row_from_action (z : Z) (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1) (i : A) {ε E c : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ c)
    (off : ∀ j, i ≠ j → |L (matrixB s.p i j) z / ((s.n:ℝ)*s.d) -
      corrAction s (family z.val z.property) i j| ≤ ε)
    (replaceH : ∀ j, |freeGram s (family z.val z.property) i j -
      c * matrixB s.p i j (family z.val z.property)| ≤ E) :
    let x := family z.val z.property
    2 * mean (w s x i) * rowV s.p i x -
      (squareCost s.n s.r ε (2*s.r+2) + 4*E + 2*Real.sqrt (globalV s.p x)) ≤
      L (rowV s.p i) z / ((s.n:ℝ)*s.d) := by
  intro x
  have hp0 : 0 ≤ s.p := by unfold Parameters.p; positivity
  have h := row_square_transfer z i hp0 hp hr (hd.symm ▸ hq : 0 < s.d) he
    (corrAction s x i) off (diag_action_error s z hd hq hr hp i)
  let B := corrB (edgeSets x) s.r s.p
  let G := fun j => rightAct (K s x) B i j + leftAct (K s x) B i j
  have hpt (j : A) : B i j * G j - 2*E ≤ B i j * corrAction s x i j := by
    have hu : |B i j| ≤ 1 := state_corrB_abs_le_one s x hp0 hp i j
    have ha : |B i j * (freeGram s x i j - c * B i j)| ≤ E := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (replaceH j)
    change B i j * (rightAct (K s x) B i j + leftAct (K s x) B i j) - 2*E ≤
      B i j * (leftAct (K s x) B i j + rightAct (K s x) B i j + 2*freeGram s x i j)
    linarith only [(abs_le.mp ha).1,mul_nonneg hc (sq_nonneg (B i j))]
  have hm := mean_le_mean hpt
  rw [mean_sub,mean_const] at hm
  apply state_row_drift_lower s x hq hp0 hp i (E := squareCost s.n s.r ε (2*s.r+2) + 4*E)
  change 2 * mean (fun j => B i j * G j) - _ ≤ _
  change 2 * mean (fun j => B i j * corrAction s x i j) - _ ≤ _ at h
  linarith only [hm,h]

theorem global_from_action (z : Z) (hd : s.d = s.q) (hq : 0 < s.q)
    (hr : 2 ≤ s.r) (hp : s.p ≤ 1) {ε c M : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ c)
    (off : ∀ i j, i ≠ j → |L (matrixB s.p i j) z / ((s.n:ℝ)*s.d) -
      corrAction s (family z.val z.property) i j| ≤ ε)
    (hK : Poincare (K s (family z.val z.property)) c)
    (hm : ∀ i, |rowMean (corrB (edgeSets (family z.val z.property)) s.r s.p) i| ≤ M)
    (hH : ∀ v, 0 ≤ quadForm (freeGram s (family z.val z.property)) v) :
    4*c*globalV s.p (family z.val z.property) - 4*c*M^2 -
      squareCost s.n s.r ε (2*s.r+2) ≤
      L (globalV s.p) z / ((s.n:ℝ)*s.d) := by
  let x := family z.val z.property
  let B := corrB (edgeSets x) s.r s.p
  have h := global_square_transfer z (by unfold Parameters.p; positivity : 0 ≤ s.p)
    hp hr (by omega : 0 < s.d) he (corrAction s x) off (diag_action_error s z hd hq hr hp)
  have bh : 0 ≤ mean (fun i => mean (fun j => B i j * freeGram s x i j)) := by
    rw [mean_mean_eq]
    exact div_nonneg (sum_gram_mul_nonneg (linkZ s x) hH) (by positivity)
  apply sqMean_drift_lower_of_rowMean_le hc hK (gram_symm (linkZ s x)) bh hm
  let F := fun i j => leftAct (K s x) B i j + rightAct (K s x) B i j
  have eq (i j : A) : matrixB s.p i j x * corrAction s x i j =
      B i j * F i j + 2 * (B i j * freeGram s x i j) := by
    change B i j * (F i j + 2 * freeGram s x i j) = _
    ring
  change 2 * mean (fun i => mean (fun j => matrixB s.p i j x * corrAction s x i j)) -
    _ ≤ _ at h
  simp only [eq,mean_add,mean_const_mul] at h
  change 2 * mean (fun i => mean (fun j => B i j * F i j)) +
      4 * mean (fun i => mean (fun j => B i j * freeGram s x i j)) -
      squareCost s.n s.r ε (2*s.r+2) ≤ L (globalV s.p) z / ((s.n:ℝ)*s.d)
  exact le_trans (le_of_eq (by ring : 2 * mean (fun i => mean (fun j => B i j * F i j)) +
      4 * mean (fun i => mean (fun j => B i j * freeGram s x i j)) -
      squareCost s.n s.r ε (2*s.r+2) =
      2 * (mean (fun i => mean (fun j => B i j * F i j)) +
        2 * mean (fun i => mean (fun j => B i j * freeGram s x i j))) -
      squareCost s.n s.r ε (2*s.r+2))) h

end
end RHM.Parts.P20S4
