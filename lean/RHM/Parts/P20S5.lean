import RHM.Correlation.Base

/-! Square remainders for the normalized seat generator on link correlations. -/
namespace RHM.Parts.P20S5
open Finset P12S1 Seats Correlation P20S2 P20S4
noncomputable section
variable (s : Parameters) {k : ℕ}
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "Z" => SimpleArr s.n s.d k s.r

def energy (z : Z) (i j : A) : ℝ :=
  (∑ t, gradient (matrixB s.p i j) t z ^ 2) / s.N

def error (s : Parameters) : ℝ := 4 * (s.r : ℝ) * stepSize s.n s.r

def linear (z : Z) (i j : A) : ℝ :=
  B s (family z.val z.property) i j * (L (matrixB s.p i j) z / s.N)

theorem square_identity (z : Z) (i j : A) :
    L (fun x => matrixB s.p i j x ^ 2) z / s.N =
      2 * linear s z i j - energy s z i j := by
  simp only [pow_two,Observables.product,linear,energy]
  change (matrixB s.p i j (family z.val z.property) * _ +
    matrixB s.p i j (family z.val z.property) * _ - _) / _ =
    2 * (matrixB s.p i j (family z.val z.property) * _) - _
  ring

theorem diagonal_gradient (hd : s.d = s.q) (z : Z) (i : A) (t : Sym2 (Seat k s.r)) :
    gradient (matrixB s.p i i) t z = 0 := by
  have eq (x : X) : matrixB s.p i i x = s.p*(1-s.p) := by
    simpa only [matrixB,Parameters.p,hd] using state_corrB_diag x i
  simp [gradient,P12S2.grad,eq]

theorem diagonal_energy (hd : s.d = s.q) (z : Z) (i : A) :
    energy s z i i = 0 := by simp [energy,diagonal_gradient s hd]

theorem diagonal_square (hd : s.d = s.q) (z : Z) (i : A) :
    L (fun x => matrixB s.p i i x ^ 2) z / s.N = 0 := by
  have h : L (matrixB s.p i i) z = 0 := diag_zero s hd z i
  simp [square_identity,diagonal_energy s hd,linear,h]

theorem energy_nonneg (z : Z) (i j : A) : 0 ≤ energy s z i j := by
  unfold energy
  positivity

variable (hd : s.d = s.q) (hr : 2 ≤ s.r) (hp : 0 ≤ s.p) (hu : s.p ≤ 1)
include hd hr hp hu in
theorem sum_squares (z : Z) (i j : A) :
    (∑ t, gradient (matrixB s.p i j) t z ^ 2) ≤ error s * s.N := by
  let f := fun t => gradient (matrixB s.p i j) t z
  have h (t) : f t ^ 2 ≤ stepSize s.n s.r * |f t| := by
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (matrix_step z i j hp hu hr t) (abs_nonneg _)
  refine (sum_le_sum fun t _ => h t).trans ?_
  rw [← mul_sum]
  have hδ : 0 ≤ stepSize s.n s.r := by unfold stepSize; positivity
  refine (mul_le_mul_of_nonneg_left (matrix_total z i j hp hu hr) hδ).trans_eq ?_
  rw [Parameters.N,Nat.cast_mul,hd,error]
  ring

variable [NeZero s.n] (hq : 0 < s.q)
include hd hr hp hu hq in
theorem energy_le (z : Z) (i j : A) : energy s z i j ≤ error s := by
  have hn : 0 < s.n := NeZero.pos _
  have hN : (0:ℝ) < s.N := by unfold Parameters.N; positivity
  exact (div_le_iff₀ hN).mpr (sum_squares s hd hr hp hu z i j)

def rowEnergy (z : Z) (i : A) := mean (energy s z i)
def globalEnergy (z : Z) := mean (rowEnergy s z)
def globalV (x : X) := sqMean (B s x)

omit [NeZero s.n] in
theorem row_identity (z : Z) (i : A) :
    L (rowV s.p i) z / s.N = 2 * mean (linear s z i) - rowEnergy s z i := by
  unfold rowV
  rw [L_mean s z (fun j x => matrixB s.p i j x ^ 2)]
  simp only [square_identity,mean_sub,mean_const_mul,rowEnergy]

omit [NeZero s.n] in
theorem global_identity (z : Z) :
    L (globalV s) z / s.N =
      2 * mean (fun i => mean (linear s z i)) - globalEnergy s z := by
  change L (fun x => mean fun i => rowV s.p i x) z / s.N = _
  rw [L_mean s z (rowV s.p)]
  simp only [row_identity,mean_sub,mean_const_mul,globalEnergy]


private theorem mean_interval {f : A → ℝ} {C : ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ C) :
    0 ≤ mean f ∧ mean f ≤ C := by
  constructor
  · simpa only [mean_const] using mean_le_mean (fun i => (h i).1)
  · simpa only [mean_const] using mean_le_mean (fun i => (h i).2)

include hd hr hp hu hq
theorem row_bounds (z : Z) (i : A) :
    0 ≤ rowEnergy s z i ∧ rowEnergy s z i ≤ error s :=
  mean_interval s (fun j => ⟨energy_nonneg s z i j,energy_le s hd hr hp hu hq z i j⟩)

theorem global_bounds (z : Z) :
    0 ≤ globalEnergy s z ∧ globalEnergy s z ≤ error s :=
  mean_interval s (row_bounds s hd hr hp hu hq z)

theorem row_max_le (z : Z) : (⨆ i, rowEnergy s z i) ≤ error s :=
  ciSup_le fun i => (row_bounds s hd hr hp hu hq z i).2

/-- Only off-diagonal entries require an approximation. The diagonal is
charged separately for the proposed comparison matrix M. -/
theorem row_compare (z : Z) (i : A) (M : A → ℝ) {c b : ℝ} (hc : 0 ≤ c)
    (hoff : ∀ j, i ≠ j → |L (matrixB s.p i j) z / s.N - M j| ≤ c)
    (hdiag : |M i| ≤ b) :
    2 * mean (fun j => B s (family z.val z.property) i j * M j) -
      (2 * (c + b / s.n) + error s) ≤ L (rowV s.p i) z / s.N := by
  let x := family z.val z.property
  let D := fun j => L (matrixB s.p i j) z / s.N
  have h (j : A) : |linear s z i j - B s x i j * M j| ≤ |D j - M j| := by
    change |B s x i j * D j - B s x i j * M j| ≤ _
    rw [← mul_sub,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (state_corrB_abs_le_one s x hp hu i j)
  have hi : |D i - M i| ≤ b := by
    have hz : L (matrixB s.p i i) z = 0 := diag_zero s hd z i
    simpa [D,hz] using hdiag
  have ha := diagonal_cost s i (fun j => linear s z i j - B s x i j * M j) c b hc
    (fun j hj => (h j).trans (hoff j hj)) ((h i).trans hi)
  rw [mean_sub] at ha
  rw [row_identity]
  dsimp only [x] at ha
  linarith only [neg_le_of_abs_le ha,(row_bounds s hd hr hp hu hq z i).2]

theorem global_compare (z : Z) (M : A → A → ℝ) {c b : ℝ} (hc : 0 ≤ c)
    (hoff : ∀ i j, i ≠ j → |L (matrixB s.p i j) z / s.N - M i j| ≤ c)
    (hdiag : ∀ i, |M i i| ≤ b) :
    2 * mean (fun i => mean (fun j => B s (family z.val z.property) i j * M i j)) -
      (2 * (c + b / s.n) + error s) ≤ L (globalV s) z / s.N := by
  change _ ≤ L (fun x => mean fun i => rowV s.p i x) z / s.N
  rw [L_mean s z (rowV s.p)]
  have h := mean_le_mean (fun i => row_compare s hd hr hp hu hq z i (M i) hc (hoff i) (hdiag i))
  simpa only [mean_sub,mean_const_mul,mean_const] using h


/-- The row action estimate can be supplied after averaging over the column.
This allows replacement errors controlled only in mean. -/
theorem row_hD (z : Z) (i : A) (M : A → ℝ) {e : ℝ}
    (h : mean (fun j => B s (family z.val z.property) i j * M j) - e ≤
      mean (linear s z i)) :
    2 * mean (fun j => B s (family z.val z.property) i j * M j) -
      (2 * e + error s) ≤ L (rowV s.p i) z / s.N := by
  rw [row_identity]
  linarith only [h,(row_bounds s hd hr hp hu hq z i).2]

/-- Separate the two root actions M from twice the free-coordinate action H
in the format of P20S4.global_drift_lower. -/
theorem global_hD (z : Z) (M H : A → A → ℝ) {c b : ℝ} (hc : 0 ≤ c)
    (hoff : ∀ i j, i ≠ j → |L (matrixB s.p i j) z / s.N - (M i j + 2 * H i j)| ≤ c)
    (hdiag : ∀ i, |M i i + 2 * H i i| ≤ b) :
    2 * mean (fun i => mean (fun j => B s (family z.val z.property) i j * M i j)) +
    4 * mean (fun i => mean (fun j => B s (family z.val z.property) i j * H i j)) -
      (2 * (c + b / s.n) + error s) ≤ L (globalV s) z / s.N := by
  have h := global_compare s hd hr hp hu hq z (fun i j => M i j + 2 * H i j) hc hoff hdiag
  have dist (a u v : ℝ) : a * (u + 2 * v) = a * u + 2 * (a * v) := by ring
  simp only [dist,mean_add,mean_const_mul] at h
  linarith only [h]

end
end RHM.Parts.P20S5
