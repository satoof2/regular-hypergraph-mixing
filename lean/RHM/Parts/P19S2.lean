import RHM.Parts.P18S2
import RHM.Parts.P20S2
import RHM.Parts.CodegreeEndpoints
import RHM.Parts.P21S2
import RHM.MatrixBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Finite weighted bounds for the interior codegree induction.
The generator rates are normalized by N, as in `Drift.weighted_maximum_finite`. -/

namespace RHM.Parts.P19S2

open Finset Real RHM.Drift
open RHM.Parts.P21S2 (wavg wavg_mono)

variable {X I J : Type*} [Fintype X] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J]

/-- The maximum over roots in a single state. -/
noncomputable def rootMax (Y : X → I → ℝ) (x : X) : ℝ :=
  univ.sup' univ_nonempty (Y x)

omit [Fintype X] in
theorem le_rootMax (Y : X → I → ℝ) (x : X) (i : I) :
    Y x i ≤ rootMax Y x :=
  le_sup' (Y x) (mem_univ i)

omit [Fintype X] in
theorem rootMax_attains (Y : X → I → ℝ) (x : X) :
    ∃ i, Y x i = rootMax Y x := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) (Y x)
  exact ⟨i, hi.symm⟩

omit [Fintype X] in
theorem rootMax_nonneg (Y : X → I → ℝ) (x : X) (hY : ∀ i, 0 ≤ Y x i) :
    0 ≤ rootMax Y x := by
  obtain ⟨i, hi⟩ := rootMax_attains Y x
  rw [← hi]
  exact hY i

omit [Fintype X] in
theorem rootMax_unit (f : X → ℝ) :
    rootMax (fun x (_ : Unit) => f x) = f := by
  funext x
  obtain ⟨_, hi⟩ := rootMax_attains (fun x (_ : Unit) => f x) x
  exact hi.symm

/-- Jensen for the state law with masses proportional to μv². -/
theorem wavg_sqrt_le (μ v f : X → ℝ) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) (hf : ∀ x, 0 ≤ f x) :
    wavg μ v (fun x => √(f x)) ≤ √(wavg μ v f) := by
  let weight := fun x => μ x * v x ^ 2 / ∑ y, μ y * v y ^ 2
  have hweight : ∑ x, weight x = 1 := by
    simp only [weight, ← sum_div, div_self hpos.ne']
  have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := univ) (w := weight) (p := f)
    (fun x _ => div_nonneg (mul_nonneg (hm x) (sq_nonneg _)) hpos.le)
    hweight (fun x _ => hf x)
  have hsum (g : X → ℝ) : ∑ x, weight x • g x = wavg μ v g := by
    unfold wavg
    simp_rw [weight, smul_eq_mul, div_mul_eq_mul_div, ← sum_div]
  simpa only [hsum] using h

theorem wavg_affine (μ v f : X → ℝ) (k e : ℝ)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) :
    wavg μ v (fun x => k * f x + e) = k * wavg μ v f + e := by
  unfold wavg
  simp_rw [mul_add, mul_left_comm (μ _ * _ ^ 2) k]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, add_div, mul_div_assoc]
  congr 1
  field_simp

/-- Assemble the all-free drift from the averaged square rule and the
Poincaré lower bound in each coordinate, with its marginal error. -/
theorem unrooted_drift {ℓ : ℕ} (G V c marginal ε : ℝ) (energy : Fin ℓ → ℝ)
    (hgen : 2 * (∑ i, energy i) - ε ≤ G)
    (hcompare : ∀ i, c * V - marginal ≤ energy i) :
    2 * ℓ * c * V - (2 * ℓ * marginal + ε) ≤ G := by
  have h := sum_le_sum (s := univ) (fun i _ => hcompare i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [hgen, h]

/-- Bound the fixed-coordinate energy by releasing its root. The weights
include the uniform averaging factor on (free coordinates, released vertex). -/
theorem fixed_coordinate_bound {Z : Type*} (s : Finset Z) (w u uReleased : Z → ℝ)
    (c V M outgoing energy : ℝ) (hw : ∀ z ∈ s, 0 ≤ w z)
    (hcurrent : ∑ z ∈ s, w z * u z ^ 2 ≤ 1)
    (hreleased : ∑ z ∈ s, w z * uReleased z ^ 2 ≤ M)
    (hout : c * V ≤ outgoing)
    (henergy : energy = outgoing - ∑ z ∈ s, w z * u z * uReleased z) :
    c * V - √M ≤ energy := by
  have hsecond : 0 ≤ ∑ z ∈ s, w z * uReleased z ^ 2 :=
    sum_nonneg fun z hz => mul_nonneg (hw z hz) (sq_nonneg _)
  have hsq := (RHM.MatrixBounds.weighted_cs s w u uReleased hw).trans
    ((mul_le_mul_of_nonneg_right hcurrent hsecond).trans (by simpa using hreleased))
  have hin := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  linarith only [hout, hin, henergy]

/-- Assemble the rooted drift. Free-coordinate contributions are nonnegative.
Each frozen coordinate uses the inflow bound after releasing that root. -/
theorem rooted_drift {a : ℕ} (G V c M ε freeEnergy : ℝ)
    (energy : Fin a → ℝ)
    (hgen : 2 * (freeEnergy + ∑ i, energy i) - ε ≤ G)
    (hfree : 0 ≤ freeEnergy) (hfixed : ∀ i, c * V - √M ≤ energy i) :
    2 * a * c * V - (2 * a * √M + ε) ≤ G := by
  have h := sum_le_sum (s := univ) (fun i _ => hfixed i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [hgen, hfree, h]

/-- The V₀ stage, with a single observable and hence zero entropy cost.
The comparison in each free coordinate has error at most k * R + d. -/
theorem unrooted_maximum_step (μ v V₀ R : X → ℝ) (c r : RHM.Kernel X)
    (ℓ : ℕ) (energy : X → Fin ℓ → ℝ) (cP k d ε l δ V D K : ℝ)
    (hl : 0 < l) (hd : 0 ≤ δ) (hk : 0 ≤ k) (hmarg : 0 ≤ d) (hε : 0 ≤ ε)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x * r x y = μ y * r y x) (hc : ∀ x y, r x y ≤ c x y)
    (hstep : ∀ x y, 0 < c x y → |V₀ x - V₀ y| ≤ δ)
    (hv : ∀ x, ∑ y, c x y * |V₀ x - V₀ y| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y - r x y) ≤ D)
    (hR : ∀ x, 0 ≤ R x)
    (hgen : ∀ x, v x ≠ 0 → 2 * (∑ i, energy x i) - ε ≤ gen c V₀ x)
    (hcompare : ∀ x, v x ≠ 0 → ∀ i, cP * V₀ x - (k * R x + d) ≤ energy x i)
    (hpos : 0 < ∑ x, μ x * v x ^ 2)
    (henergy : (∑ x, μ x * v x * gen r v x) / (∑ x, μ x * v x ^ 2) ≤ K) :
    2 * ℓ * cP * wavg μ v V₀ ≤
      2 * ℓ * k * wavg μ v R + (2 * ℓ * d + ε) + K / l + cost l δ V D := by
  let B : X → ℝ := fun x => 2 * ℓ * k * R x + (2 * ℓ * d + ε)
  have hB (x) : 0 ≤ B x := by
    have := hR x
    dsimp [B]
    positivity
  have hdr (x) (hx : v x ≠ 0) : 2 * ℓ * cP * V₀ x - B x ≤ gen c V₀ x := by
    have h := unrooted_drift (gen c V₀ x) (V₀ x) cP (k * R x + d) ε (energy x)
      (hgen x hx) (hcompare x hx)
    dsimp [B]
    linarith only [h]
  have h := weighted_maximum_finite μ v V₀ B c r (fun x (_ : Unit) => V₀ x)
    l δ V D (2 * ℓ * cP) 0 hl hd hm hr rev hc
    (fun x _ y => hstep x y) (fun x _ => hv x) hD
    (fun _ _ => le_rfl) (fun _ => ⟨(), rfl⟩)
    (fun x hx _ => by simpa using hdr x hx) _ rfl hpos
  simp only [max_self, zero_mul, add_zero, abs_of_nonneg (hB _)] at h
  change 2 * ℓ * cP * wavg μ v V₀ ≤ wavg μ v B + _ + cost l δ V D at h
  rw [show wavg μ v B = _ from wavg_affine μ v R _ _ hpos] at h
  linarith only [h, div_le_div_of_nonneg_right henergy hl.le]

/-- The step from a−1 roots to a roots. Each maximum is statewise, and the
previous step supplies W M_{a−1} ≤ previous. -/
theorem rooted_maximum_step (μ v : X → ℝ) (Y : X → I → ℝ) (Yprev : X → J → ℝ)
    (c r : RHM.Kernel X) (a : ℕ) (energy : X → I → Fin a → ℝ)
    (freeEnergy : X → I → ℝ) (cR ε l δ V D K previous : ℝ)
    (hl : 0 < l) (hd : 0 ≤ δ) (hε : 0 ≤ ε) (hcR : 0 ≤ cR)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x * r x y = μ y * r y x) (hc : ∀ x y, r x y ≤ c x y)
    (hstep : ∀ x i y, 0 < c x y → |Y x i - Y y i| ≤ δ)
    (hv : ∀ x i, ∑ y, c x y * |Y x i - Y y i| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y - r x y) ≤ D)
    (hprev : ∀ x j, 0 ≤ Yprev x j)
    (hgen : ∀ x, v x ≠ 0 → ∀ i,
      2 * (freeEnergy x i + ∑ j, energy x i j) - ε ≤ gen c (fun y => Y y i) x)
    (hfree : ∀ x, v x ≠ 0 → ∀ i, 0 ≤ freeEnergy x i)
    (hfixed : ∀ x, v x ≠ 0 → ∀ i j, cR * Y x i - √(rootMax Yprev x) ≤ energy x i j)
    (hpos : 0 < ∑ x, μ x * v x ^ 2)
    (henergy : (∑ x, μ x * v x * gen r v x) / (∑ x, μ x * v x ^ 2) ≤ K)
    (hprevious : wavg μ v (rootMax Yprev) ≤ previous) :
    2 * a * cR * wavg μ v (rootMax Y) ≤ 2 * a * √previous + ε + K / l +
      (2 * a * cR) * (log (Fintype.card I) / l) + cost l δ V D := by
  let M := rootMax Yprev
  let B : X → ℝ := fun x => 2 * a * √(M x) + ε
  have hB (x) : 0 ≤ B x := by dsimp [B]; positivity
  have hdr (x) (hx : v x ≠ 0) (i : I) :
      2 * a * cR * rootMax Y x - 2 * a * cR * (rootMax Y x - Y x i) - B x
        ≤ gen c (fun y => Y y i) x := by
    have h := rooted_drift _ _ _ (M x) ε (freeEnergy x i) (energy x i)
      (hgen x hx i) (hfree x hx i) (hfixed x hx i)
    dsimp [B]
    linarith only [h]
  have h := weighted_maximum_finite μ v (rootMax Y) B c r Y l δ V D
    (2 * a * cR) (2 * a * cR) hl hd hm hr rev hc hstep hv hD
    (le_rootMax Y) (rootMax_attains Y) hdr _ rfl hpos
  rw [max_eq_left (show 0 ≤ 2 * (a : ℝ) * cR by positivity)] at h
  simp only [abs_of_nonneg (hB _)] at h
  change 2 * a * cR * wavg μ v (rootMax Y) ≤ wavg μ v B + _ +
    (2 * a * cR) * (log (Fintype.card I) / l) + cost l δ V D at h
  rw [show wavg μ v B = _ from wavg_affine μ v (fun x => √(M x)) _ _ hpos] at h
  have hj := (wavg_sqrt_le μ v M hm hpos (fun x => rootMax_nonneg Yprev x (hprev x))).trans
    (Real.sqrt_le_sqrt hprevious)
  have hBavg := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2 * (a : ℝ) by positivity)
  linarith only [h, hBavg, div_le_div_of_nonneg_right henergy hl.le]

/-- At a = ℓ the squared maximum gives the bound passed to the next ℓ. -/
theorem deviation_le_of_square_max (μ v R M : X → ℝ) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) (hsquare : ∀ x, M x = (R x) ^ 2)
    (bound : ℝ) (hbound : wavg μ v M ≤ bound) :
    wavg μ v R ≤ √bound := by
  have hM (x) : 0 ≤ M x := hsquare x ▸ sq_nonneg _
  have hpoint (x) : R x ≤ √(M x) := by
    rw [hsquare, Real.sqrt_sq_eq_abs]
    exact le_abs_self _
  exact (wavg_mono μ v R _ hm hpos hpoint).trans
    ((wavg_sqrt_le μ v M hm hpos hM).trans (Real.sqrt_le_sqrt hbound))

end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Finset Real RHM.Drift
open RHM.Parts.P21S2 (wavg)
noncomputable section
section Release

variable {A Z X : Type*} [Fintype A] [Nonempty A] [Fintype Z] [Nonempty Z]
    {a : ℕ}

/-- Uniform sampling, with all draws retained (including collisions). -/
def uniform (f : Z → ℝ) : ℝ := (∑ z, f z) / Fintype.card Z

/-- Keeping multiplicities allows the observable to vanish on repeated roots. -/
def roots (p : Fin a → A) : Multiset A := ∑ i, {p i}

def moment (U : X → Multiset A → Z → ℝ) (x : X) (p : Fin a → A) :=
  uniform fun z => U x (roots p) z ^ 2

def release (U : X → Multiset A → Z → ℝ) (x : X) (p : Fin a → A) :=
  uniform fun y : A => uniform fun z => U x ({y} + roots p) z ^ 2

def fixedEnergy (U : X → Multiset A → Z → ℝ) (w : X → A → A → ℝ)
    (x : X) (p : Fin (a+1) → A) (i : Fin (a+1)) :=
  uniform fun y : A => uniform fun z =>
    w x (p i) y * U x (roots p) z *
      (U x (roots p) z - U x ({y} + roots (i.removeNth p)) z)

omit [Nonempty A] [Nonempty Z] in
theorem release_eq (U : X → Multiset A → Z → ℝ) (x : X)
    (p : Fin a → A) (i : Fin (a+1)) :
    release U x p = uniform fun y => moment U x (i.insertNth (α := fun _ => A) y p) := by
  unfold release moment
  congr 1
  funext y
  have eq : roots (i.insertNth (α := fun _ => A) y p) = {y} + roots p := by
    unfold roots
    rw [Fin.sum_univ_succAbove _ i]
    simp
  rw [eq]

theorem release_nonneg (U : X → Multiset A → Z → ℝ) (x : X) (p : Fin a → A) :
    0 ≤ release U x p := by
  unfold release uniform
  exact div_nonneg (sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)

omit [Nonempty A] [Nonempty Z] in
private theorem uniform_prod (f : A → Z → ℝ) :
    uniform (fun y => uniform (f y)) =
      ∑ t : A × Z, ((Fintype.card A : ℝ) * Fintype.card Z)⁻¹ * f t.1 t.2 := by
  unfold uniform
  rw [Fintype.sum_prod_type, ← sum_div]
  simp_rw [← mul_sum]
  ring

/-- A row bound and pointwise bounds suffice for every frozen coordinate.
The previous maximum is over all shorter tuples; no distinguished release
position or separate second-moment estimates are required. -/
theorem fixedEnergy_lower (U : X → Multiset A → Z → ℝ) (w : X → A → A → ℝ)
    (x : X) (p : Fin (a+1) → A) (i : Fin (a+1)) (c : ℝ)
    (hw : ∀ y, 0 ≤ w x (p i) y) (hw1 : ∀ y, w x (p i) y ≤ 1)
    (hrow : c ≤ uniform (w x (p i))) (hu : ∀ z, |U x (roots p) z| ≤ 1) :
    c * moment U x p - √(rootMax (release (a := a) U) x) ≤ fixedEnergy U w x p i := by
  let d := ((Fintype.card A : ℝ) * Fintype.card Z)⁻¹
  let u := U x (roots p)
  let v := fun y : A => U x ({y} + roots (i.removeNth p))
  let b := w x (p i)
  have hd : 0 ≤ d := by unfold d; positivity
  have weight (t : A × Z) : d * b t.1 ≤ d := mul_le_of_le_one_right hd (hw1 _)
  refine fixed_coordinate_bound (univ : Finset (A × Z)) (fun t => d * b t.1)
    (fun t => u t.2) (fun t => v t.1 t.2) _ _ _ (uniform b * moment U x p) _
    (fun t _ => mul_nonneg hd (hw _)) ?_ ?_ ?_ ?_
  · calc
      _ ≤ ∑ _t : A × Z, d := by
        apply sum_le_sum
        intro t _
        have sq : u t.2 ^ 2 ≤ 1 := by
          have aux : |u t.2| ≤ 1 := hu _
          nlinarith [sq_abs (u t.2), abs_nonneg (u t.2)]
        exact (mul_le_of_le_one_right (mul_nonneg hd (hw _)) sq).trans (weight t)
      _ = 1 := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
        exact mul_inv_cancel₀ (by positivity)
  · apply le_trans _ (le_rootMax (release U) x (i.removeNth p))
    unfold release
    rw [uniform_prod]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (weight t) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hrow (div_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · have out : uniform b * moment U x p =
        ∑ t : A × Z, d * b t.1 * (u t.2)^2 := by
      unfold moment uniform
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
      unfold u d
      ring
    unfold fixedEnergy
    rw [uniform_prod, out, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    dsimp [d,b,u,v]
    ring

/-- The fixed-coordinate input to the finite maximum step follows from
the row lower bound and the uniform bounds on the observable and weights. -/
theorem released_maximum_step [Fintype X]
    (μ v : X → ℝ) (U : X → Multiset A → Z → ℝ) (w : X → A → A → ℝ)
    (c r : RHM.Kernel X) (a : ℕ) (freeEnergy : X → (Fin (a+1) → A) → ℝ)
    (cR ε l δ V D K : ℝ)
    (hl : 0 < l) (hd : 0 ≤ δ) (hε : 0 ≤ ε) (hcR : 0 ≤ cR)
    (hm : ∀ x, 0 ≤ μ x) (hr : ∀ x y, 0 ≤ r x y)
    (rev : ∀ x y, μ x * r x y = μ y * r y x) (hc : ∀ x y, r x y ≤ c x y)
    (hstep : ∀ x (p : Fin (a+1) → A) y, 0 < c x y →
      |moment U x p - moment U y p| ≤ δ)
    (hv : ∀ x (p : Fin (a+1) → A), ∑ y, c x y * |moment U x p - moment U y p| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y - r x y) ≤ D)
    (hgen : ∀ x, v x ≠ 0 → ∀ p, 2 * (freeEnergy x p + ∑ i, fixedEnergy U w x p i) - ε
      ≤ gen c (fun y => moment U y p) x)
    (hfree : ∀ x, v x ≠ 0 → ∀ p, 0 ≤ freeEnergy x p)
    (hw : ∀ x, v x ≠ 0 → ∀ i j, 0 ≤ w x i j ∧ w x i j ≤ 1)
    (hrow : ∀ x, v x ≠ 0 → ∀ i, cR ≤ uniform (w x i))
    (hu : ∀ x, v x ≠ 0 → ∀ (p : Fin (a+1) → A) z, |U x (roots p) z| ≤ 1)
    (hpos : 0 < ∑ x, μ x * v x ^ 2)
    (henergy : (∑ x, μ x * v x * gen r v x) / (∑ x, μ x * v x ^ 2) ≤ K) :
    2 * ((a+1 : ℕ) : ℝ) * cR * wavg μ v (rootMax (moment (a := a+1) U)) ≤
      2 * ((a+1 : ℕ) : ℝ) * √(wavg μ v (rootMax (release (a := a) U))) + ε + K / l +
      (2 * ((a+1 : ℕ) : ℝ) * cR) * (log (Fintype.card A ^ (a+1) : ℕ) / l) + cost l δ V D := by
  have h := rooted_maximum_step μ v (moment (a := a+1) U) (release (a := a) U)
    c r (a+1) (fixedEnergy U w) freeEnergy cR ε l δ V D K _ hl hd hε hcR hm hr rev hc
    hstep hv hD (release_nonneg U) hgen hfree
    (fun x hx p i => fixedEnergy_lower U w x p i cR (fun y => (hw x hx _ y).1)
      (fun y => (hw x hx _ y).2) (hrow x hx _) (hu x hx p)) hpos henergy le_rfl
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

end Release
end
end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Real Filter RHM.Drift

/-- A normalized finite-window inequality. The error e may contain the
collision, marginal and square-rule errors. Only its limit is used. -/
def Window (a : ℕ) (Y B : ℕ → ℝ) : Prop :=
  ∃ b K α V D : ℝ, ∃ e : ℕ → ℝ, 0 < b ∧ Tendsto e atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in atTop, 0 ≤ Y n ∧ b * Y n ≤
      B n + e n + K / √(n:ℝ) + b * (log (n ^ a : ℕ) / √(n:ℝ)) +
        cost (√(n:ℝ)) (α/(n:ℝ)) V D

theorem Window.zero {a : ℕ} {Y B : ℕ → ℝ} (h : Window a Y B)
    (hb : Tendsto B atTop (nhds 0)) : Tendsto Y atTop (nhds 0) := by
  obtain ⟨b,K,α,V,D,e,bp,he,step⟩ := h
  refine weighted_maximum_tendsto Y (fun n => B n + e n) (fun n => n ^ a)
    b K b α V D 1 a bp one_pos ?_ ?_ step
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_natCast,one_mul,Nat.cast_pow]
    exact ⟨one_le_pow₀ hn, le_rfl⟩
  · simpa only [add_zero] using hb.add he

/-- First take the free second moment to zero, then release one fewer
coordinate per step. The previous maximum is taken before state averaging. -/
theorem rooted_limit {ℓ : ℕ} (M : ℕ → ℕ → ℝ)
    (h0 : Tendsto (M 0) atTop (nhds 0))
    (step : ∀ a, a < ℓ → Window (a+1) (M (a+1))
      (fun n => 2 * ((a+1 : ℕ) : ℝ) * √(M a n))) :
    ∀ a ≤ ℓ, Tendsto (M a) atTop (nhds 0) := by
  intro a
  induction a with
  | zero => exact fun _ => h0
  | succ a ih =>
    intro ha
    apply (step a ha).zero
    simpa only [sqrt_zero, mul_zero] using
      ((ih (by omega)).sqrt.const_mul (2 * ((a+1 : ℕ) : ℝ)))

/-- Outer codegree induction. R ℓ is the weighted maximum deviation,
M ℓ a the weighted maximum of the partial square average with a roots. -/
theorem interior_limit (r : ℕ) (R : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ → ℝ)
    (base : Tendsto (R 1) atTop (nhds 0))
    (free : ∀ ℓ, 1 ≤ ℓ → ℓ+1 ≤ r-1 → ∃ k : ℝ,
      Window 0 (M (ℓ+1) 0) (fun n => k * R ℓ n))
    (root : ∀ ℓ, 1 ≤ ℓ → ℓ+1 ≤ r-1 → ∀ a, a < ℓ+1 →
      Window (a+1) (M (ℓ+1) (a+1)) (fun n => 2 * ((a+1 : ℕ) : ℝ) * √(M (ℓ+1) a n)))
    (last : ∀ ℓ, 1 ≤ ℓ → ℓ+1 ≤ r-1 → ∀ᶠ n in atTop,
      0 ≤ R (ℓ+1) n ∧ R (ℓ+1) n ≤ √(M (ℓ+1) (ℓ+1) n)) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r-1 → Tendsto (R ℓ) atTop (nhds 0) := by
  intro ℓ
  induction ℓ with
  | zero => intro h; omega
  | succ ℓ ih =>
    intro _ top
    by_cases h : ℓ = 0
    · subst ℓ; exact base
    have lo : 1 ≤ ℓ := by omega
    obtain ⟨k,win⟩ := free ℓ lo top
    have z := win.zero (by simpa only [mul_zero] using (ih lo (by omega)).const_mul k)
    have t := rooted_limit (M (ℓ+1)) z (root ℓ lo top) (ℓ+1) le_rfl
    exact squeeze_zero' ((last ℓ lo top).mono fun _ h => h.1)
      ((last ℓ lo top).mono fun _ h => h.2) (by simpa only [sqrt_zero] using t.sqrt)

end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Finset Real RHM.P17S1 RHM.P17S2
open RHM.Parts.P21S2 (wavg)
noncomputable section

variable {A X : Type*} {a k : ℕ}

theorem roots_cons (y : A) (z : Fin k → A) :
    roots (Fin.cons (α := fun _ => A) y z) = {y} + roots z := by
  unfold roots
  rw [Fin.sum_univ_succ]
  simp

/-- U with k independently sampled free positions. -/
def sample (U : X → Multiset A → ℝ) (k : ℕ) (x : X) (s : Multiset A) (z : Fin k → A) :=
  U x (s + roots z)

theorem release_sample [Fintype A] (U : X → Multiset A → ℝ) (a k : ℕ) :
    release (a := a) (sample U k) = moment (a := a) (sample U (k+1)) := by
  funext x p
  let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
  unfold release moment
  rw [uniform_prod]
  unfold uniform
  rw [← Fintype.card_congr e, ← Equiv.sum_comp e, Fintype.card_prod, Nat.cast_mul,
    div_eq_inv_mul, mul_sum]
  apply sum_congr rfl
  intro t _
  have et : roots (e t) = {t.1} + roots t.2 := roots_cons t.1 t.2
  simp only [sample, et, add_assoc, add_left_comm, add_comm]

theorem terminal_square [Fintype A] [Nonempty A] (U : X → Multiset A → ℝ)
    (ℓ : ℕ) (x : X) :
    rootMax (moment (a := ℓ) (sample U 0)) x =
      (rootMax (fun x (p : Fin ℓ → A) => |U x (roots p)|) x)^2 := by
  let R := fun x (p : Fin ℓ → A) => |U x (roots p)|
  let Y := moment (a := ℓ) (sample U 0)
  have sq (p : Fin ℓ → A) : Y x p = (R x p)^2 := by
    have empty (z : Fin 0 → A) : roots z = 0 := by simp [roots]
    simp [Y, moment, sample, uniform, empty, R, sq_abs]
  obtain ⟨p,hp⟩ := rootMax_attains Y x
  obtain ⟨q,hq⟩ := rootMax_attains R x
  change rootMax Y x = (rootMax R x)^2
  apply le_antisymm
  · rw [← hp, sq]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_rootMax R x p) _
  · rw [← hq, ← sq]
    exact le_rootMax Y x q

theorem terminal_average [Fintype X] [Fintype A] [Nonempty A]
    (μ v : X → ℝ) (U : X → Multiset A → ℝ) (ℓ : ℕ) (hm : ∀ x, 0 ≤ μ x)
    (hpos : 0 < ∑ x, μ x * v x ^ 2) :
    wavg μ v (rootMax (fun x (p : Fin ℓ → A) => |U x (roots p)|)) ≤
      √(wavg μ v (rootMax (moment (a := ℓ) (sample U 0)))) :=
  deviation_le_of_square_max μ v _ _ hm hpos (terminal_square U ℓ) _ le_rfl

theorem roots_toFinset [DecidableEq A] (p : Fin a → A) :
    (roots p).toFinset = univ.image p := by
  have eq : roots p = (univ : Finset (Fin a)).val.map p := by
    rw [← Multiset.sum_map_singleton ((univ : Finset (Fin a)).val.map p), Multiset.map_map]
    rfl
  rw [eq]
  ext i
  simp

variable {n r d : ℕ}

/-- The centering is applied only on distinct tuples, including at the
last stage of the root recursion. -/
def centered (ℓ : ℕ) (p : ℝ) (x : State n r d) (s : Multiset (Fin n)) :=
  if s.toFinset.card = ℓ then
    (Nat.factorial (r-ℓ) : ℝ) * edgeCount (edgeSets x) s.toFinset /
      (n : ℝ) ^ (r-ℓ) - p
  else 0

theorem centered_eq (ℓ : ℕ) (p : ℝ) (x : State n r d) (z : Fin ℓ → Fin n) :
    centered ℓ p x (roots z) = codeg (edgeSets x) r ℓ z -
      (if Function.Injective z then p else 0) := by
  classical
  have iff : (univ.image z).card = ℓ ↔ Function.Injective z := by
    simpa [Set.injective_iff_injOn_univ] using (card_image_iff (s := univ) (f := z))
  unfold centered codeg
  by_cases h : Function.Injective z <;> simp [roots_toFinset, iff, h]

/-- Exact correction to the marginal after zero extension. -/
theorem centered_marginal (x : State n r d) (p : ℝ) (hn : 0 < n) (ha : a+1 ≤ r)
    (i : Fin (a+1)) (z : Fin a → Fin n) :
    uniform (fun y => centered (a+1) p x (roots (i.insertNth y z))) =
      centered a p x (roots z) + (if Function.Injective z then p * a / n else 0) := by
  classical
  unfold uniform
  simp_rw [centered_eq]
  rw [sum_sub_distrib, Fintype.card_fin, sub_div, state_codeg_marginal x ha hn]
  by_cases hz : Function.Injective z
  · have cnt : (univ.filter (fun y => Function.Injective (i.insertNth y z))) =
        univ \ univ.image z := by
      ext y
      simp [insertNth_injective_iff, hz, Set.mem_range]
    rw [← sum_filter, cnt, sum_const, nsmul_eq_mul, if_pos hz,
      card_sdiff (subset_univ _), card_image_of_injective _ hz, card_univ,
      card_univ, Fintype.card_fin, Fintype.card_fin]
    have an : a ≤ n := by simpa using Fintype.card_le_of_injective z hz
    rw [Nat.cast_sub an, if_pos hz]
    field_simp
    ring
  · simp [insertNth_injective_iff, hz]

theorem centered_marginal_bound [NeZero n] (x : State n r d) (p : ℝ) (hp : 0 ≤ p)
    (ha : a+1 ≤ r) (i : Fin (a+1)) (z : Fin a → Fin n) :
    |uniform (fun y => centered (a+1) p x (roots (i.insertNth y z)))| ≤
      rootMax (fun h (t : Fin a → Fin n) => |centered a p h (roots t)|) x + p*a/n := by
  rw [centered_marginal x p (NeZero.pos _) ha]
  refine (abs_add_le _ _).trans (add_le_add (le_rootMax
    (fun h (t : Fin a → Fin n) => |centered a p h (roots t)|) x z) ?_)
  split
  · exact le_of_eq (abs_of_nonneg (by positivity))
  · rw [abs_zero]; positivity

end
end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Finset RHM.Parts.P18S2 RHM.Parts.P20S2
noncomputable section
variable {A : Type*} [Fintype A] [Nonempty A] {a : ℕ}

/-- Average of the vertex Dirichlet form over all other coordinates. -/
def sliceEnergy (w : A → A → ℝ) (u : (Fin (a+1) → A) → ℝ) (i : Fin (a+1)) :=
  mean fun z : Fin a → A =>
    let f := fun y => u (i.insertNth y z)
    RHM.inner f (vertexOp w f)

omit [Nonempty A] in
theorem slice_nonneg (w : A → A → ℝ) (u : (Fin (a+1) → A) → ℝ)
    (i : Fin (a+1)) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) :
    0 ≤ sliceEnergy w u i := by
  unfold sliceEnergy mean
  refine div_nonneg (sum_nonneg fun z _ => ?_) (by positivity)
  dsimp only
  rw [inner_vertexOp_eq w _ hs]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw _ _) (sq_nonneg _)) (by positivity)

omit [Nonempty A] in
theorem mean_slice (u : (Fin (a+1) → A) → ℝ) (i : Fin (a+1)) :
    mean (fun z : Fin a → A => mean (fun y => u (i.insertNth y z))) = mean u := by
  let e := Fin.insertNthEquiv (fun _ : Fin (a+1) => A) i
  rw [mean_comm]
  change uniform (fun y : A => uniform (fun z : Fin a → A => u (e (y,z)))) = uniform u
  rw [uniform_prod]
  unfold uniform
  rw [← Fintype.card_congr e, ← Equiv.sum_comp e, Fintype.card_prod, Nat.cast_mul,
    div_eq_inv_mul, mul_sum]

theorem slice_lower (w : A → A → ℝ) (u : (Fin (a+1) → A) → ℝ)
    (i : Fin (a+1)) {τ α B : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (relay : RelayCondition w τ α) (hu : ∀ z, |u z| ≤ 1)
    (hm : ∀ z : Fin a → A, |mean (fun y => u (i.insertNth y z))| ≤ B) :
    α * τ / (α + 4) * mean (fun t => u t ^ 2) - α * τ / (α + 4) * B ≤
      sliceEnergy w u i := by
  let c := α * τ / (α + 4)
  let f := fun (z : Fin a → A) y => u (i.insertNth y z)
  have pt (z : Fin a → A) :
      c * mean (fun y => f z y ^ 2) - c * B ≤ RHM.inner (f z) (vertexOp w (f z)) := by
    have one : |mean (f z)| ≤ 1 := (abs_mean_le (f z)).trans
      ((mean_le_mean (g := fun _ => 1) (fun y => hu _)).trans (mean_const 1).le)
    have sq : mean (f z) ^ 2 ≤ B := by
      rw [← sq_abs, pow_two]
      exact (mul_le_of_le_one_right (abs_nonneg _) one).trans (hm z)
    have h := poincare_of_relay w (f z) hτ hα hw hs relay
    rw [variance_eq, mul_sub] at h
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left sq
      (show 0 ≤ c by unfold c; positivity)) _) h
  have h := mean_le_mean pt
  rw [mean_sub, mean_const, mean_const_mul] at h
  rw [← mean_slice (fun t => u t ^ 2) i]
  exact h

end
end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Finset RHM.P17S1 RHM.P17S2 RHM.Parts.P18S2
variable {n r d ℓ : ℕ}

/-- Delete the prescribed vertices from every completing edge. -/
theorem centered_unit (x : State n r d) (s : Multiset (Fin n)) (ℓ : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    |centered ℓ p x s| ≤ 1 := by
  unfold centered
  split
  · rename_i hs
    let I := s.toFinset
    have cnt : edgeCount (edgeSets x) I ≤ n.choose (r-ℓ) := by
      have eq : n.choose (r-ℓ) = (powersetCard (r-ℓ) (univ : Finset (Fin n))).card := by
        simp [card_powersetCard]
      rw [eq]
      unfold edgeCount
      apply card_le_card_of_injOn (fun e => e \ I)
      · intro e he
        obtain ⟨m, sub⟩ := mem_filter.mp he
        exact mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_sdiff sub, edgeSets_card x e m, show I.card = ℓ from hs]⟩
      · intro e he f hf eq
        exact (sdiff_union_of_subset (mem_filter.mp he).2).symm.trans
          ((congrArg (· ∪ I) eq).trans (sdiff_union_of_subset (mem_filter.mp hf).2))
    have bound : (r-ℓ).factorial * edgeCount (edgeSets x) I ≤ n^(r-ℓ) := (Nat.mul_le_mul_left (r-ℓ).factorial cnt).trans (by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n (r-ℓ))
    have le : ((r-ℓ).factorial : ℝ) * edgeCount (edgeSets x) s.toFinset /
        (n:ℝ)^(r-ℓ) ≤ 1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast bound
    exact abs_sub_le_iff.mpr ⟨by linarith, by
      have nn : 0 ≤ ((r-ℓ).factorial : ℝ) * edgeCount (edgeSets x) s.toFinset /
          (n:ℝ)^(r-ℓ) := by positivity
      linarith⟩
  · simp

theorem centered_slice_lower [NeZero n] (x : State n r d) (w : Fin n → Fin n → ℝ)
    (i : Fin (ℓ+1)) (hℓ : ℓ+1 ≤ r) {p τ α : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hτ : 0 < τ) (hα : 0 < α) (hw : ∀ y z, 0 ≤ w y z) (hs : ∀ y z, w y z = w z y)
    (relay : RelayCondition w τ α) :
    let u := fun z : Fin (ℓ+1) → Fin n => centered (ℓ+1) p x (roots z)
    let R := rootMax (fun h (t : Fin ℓ → Fin n) => |centered ℓ p h (roots t)|) x
    let c := α * τ / (α + 4)
    c * mean (fun t => u t ^ 2) - (c * R + c * (p*ℓ/n)) ≤ sliceEnergy w u i := by
  dsimp only
  rw [← mul_add]
  exact slice_lower w _ i hτ hα hw hs relay
    (fun z => centered_unit x _ _ hp hp1) (centered_marginal_bound x p hp hℓ i)

end RHM.Parts.P19S2

namespace RHM.Parts.P19S2
open Finset Filter
open RHM.Parts.P21S2 (wavg)
noncomputable section

/-- Allow a larger probability space than the state space, for instance
a state with a weight index. The zero-size convention is only for sequences. -/
structure InteriorLaw (Ω : Type*) [Fintype Ω] where
  s : Parameters
  state : Ω → State s.n s.r s.d
  μ : Ω → ℝ
  v : Ω → ℝ

namespace InteriorLaw
variable {Ω : Type*} [Fintype Ω] (L : InteriorLaw Ω)

def obs (ℓ : ℕ) (x : Ω) : Multiset (Fin L.s.n) → ℝ :=
  centered ℓ L.s.p (L.state x)

def R (ℓ : ℕ) : ℝ :=
  if hn : 0 < L.s.n then
    letI : NeZero L.s.n := ⟨hn.ne'⟩
    wavg L.μ L.v (rootMax (fun x (p : Fin ℓ → Fin L.s.n) => |L.obs ℓ x (roots p)|))
  else 0

def M (ℓ a : ℕ) : ℝ :=
  if hn : 0 < L.s.n then
    letI : NeZero L.s.n := ⟨hn.ne'⟩
    wavg L.μ L.v (rootMax (moment (a := a) (sample (L.obs ℓ) (ℓ-a))))
  else 0

theorem base (hd : L.s.d = L.s.q) : L.R 1 = 0 := by
  unfold R
  split
  · rename_i hn
    letI : NeZero L.s.n := ⟨hn.ne'⟩
    have zero (x : Ω) (z : Fin 1 → Fin L.s.n) : L.obs 1 x (roots z) = 0 := by
      unfold obs
      rw [centered_eq, if_pos (show Function.Injective z from
        fun _ _ _ => Subsingleton.elim _ _)]
      have ez : z = fun _ => z 0 := by
        funext i
        exact congrArg z (Subsingleton.elim _ _)
      rw [ez, CodegreeEndpoints.codeg_one_eq_p L.s _ hd, sub_self]
    have mx (x : Ω) : rootMax (fun x (z : Fin 1 → Fin L.s.n) =>
        |L.obs 1 x (roots z)|) x = 0 := by
      obtain ⟨z,eq⟩ := rootMax_attains (fun x (z : Fin 1 → Fin L.s.n) =>
        |L.obs 1 x (roots z)|) x
      rw [← eq,zero,abs_zero]
    simp [wavg,mx]
  · rfl

theorem last (ℓ : ℕ) (hm : ∀ x, 0 ≤ L.μ x)
    (hpos : 0 < ∑ x, L.μ x * L.v x ^ 2) :
    0 ≤ L.R ℓ ∧ L.R ℓ ≤ Real.sqrt (L.M ℓ ℓ) := by
  unfold R M
  by_cases hn : 0 < L.s.n
  · letI : NeZero L.s.n := ⟨hn.ne'⟩
    rw [dif_pos hn, dif_pos hn, Nat.sub_self]
    refine ⟨?_,terminal_average L.μ L.v (L.obs ℓ) ℓ hm hpos⟩
    exact div_nonneg (sum_nonneg fun x _ => mul_nonneg
      (mul_nonneg (hm x) (sq_nonneg _)) (rootMax_nonneg _ _ (fun _ => abs_nonneg _))) hpos.le
  · simp [hn]

end InteriorLaw

/-- The only recursive inputs are the free and rooted finite windows.
Both the base and the transition back to absolute deviations are derived. -/
theorem interior_codegree_limit {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (r : ℕ) (L : ∀ n, InteriorLaw (Ω n))
    (admissible : ∀ᶠ n in atTop, (L n).s.d = (L n).s.q ∧
      (∀ x, 0 ≤ (L n).μ x) ∧ 0 < ∑ x, (L n).μ x * (L n).v x ^ 2)
    (free : ∀ ℓ, 1 ≤ ℓ → ℓ+1 ≤ r-1 → ∃ k : ℝ,
      Window 0 (fun n => (L n).M (ℓ+1) 0) (fun n => k * (L n).R ℓ))
    (root : ∀ ℓ, 1 ≤ ℓ → ℓ+1 ≤ r-1 → ∀ a, a < ℓ+1 →
      Window (a+1) (fun n => (L n).M (ℓ+1) (a+1))
        (fun n => 2 * ((a+1 : ℕ) : ℝ) * Real.sqrt ((L n).M (ℓ+1) a))) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r-1 → Tendsto (fun n => (L n).R ℓ) atTop (nhds 0) := by
  refine interior_limit r (fun ℓ n => (L n).R ℓ) (fun ℓ a n => (L n).M ℓ a)
    ?_ free root ?_
  · exact tendsto_const_nhds.congr' (admissible.mono fun n h => ((L n).base h.1).symm)
  · intro ℓ _ _
    exact admissible.mono fun n h => (L n).last _ h.2.1 h.2.2

end
end RHM.Parts.P19S2
