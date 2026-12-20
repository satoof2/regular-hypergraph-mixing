import RHM.Correlation.Ready

namespace RHM.Correlation
open Finset Parts.P20S4 Parts.P20S2 Parts.P19S1 LowerDegrees
noncomputable section
variable (s : Parameters)
local notation "StateX" => State s.n s.r s.d
variable {W : (State s.n s.r s.d → ℝ) → ℝ} {K D : ℝ}

lemma Wadd (hw : Admissible s W K D) (f g : StateX → ℝ) :
    W (fun x => f x + g x) = W f + W g := by
  obtain ⟨I,inst,μ,v,t,u,h,e⟩ := represent s hw
  rw [e,e f,e g]
  simp only [Parts.P21S2.wavg,mul_add,sum_add_distrib,add_div]

lemma Wmul (hw : Admissible s W K D) (c : ℝ) (f : StateX → ℝ) :
    W (fun x => c * f x) = c * W f := by
  obtain ⟨I,inst,μ,v,t,u,h,e⟩ := represent s hw
  rw [e,e f]
  unfold Parts.P21S2.wavg
  rw [← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

lemma Wconst (hw : Admissible s W K D) (c : ℝ) :
    W (fun _ => c) = c := by
  obtain ⟨I,inst,μ,v,t,u,h,e⟩ := represent s hw
  rw [e]
  unfold Parts.P21S2.wavg
  rw [← sum_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

lemma sqErr_pos : 0 ≤ squareError s := by
  unfold squareError squareCost stepSize entryError cost penalty
  positivity

lemma HErr_pos {η : ℝ} (hη : 0 < η) (x : StateX) : 0 ≤ Herror s x η := by
  have h := Rpos s (s.r-1) x
  unfold Herror
  positivity

def Hbudget (η V R : ℝ) :=
  (↑(s.r-1):ℝ) * (Real.sqrt V / η + ((s.r-1).factorial:ℝ)/η/s.n +
    (R + ((((s.r-1).choose 2 + (s.r-1) : ℕ) : ℝ)/s.n)))

lemma H_average (hw : Admissible s W K D) {η : ℝ} (hη : 0 < η) :
    W (fun x => Herror s x η) ≤
      Hbudget s η (W (globalV s.p)) (W (R s (s.r-1))) := by
  have h := Wsqrt s hw (globalV s.p) (by
    intro x
    unfold globalV sqMean mean
    positivity)
  unfold Herror Hbudget
  rw [Wmul s hw,Wadd s hw,Wadd s hw,Wadd s hw,Wconst s hw,Wconst s hw]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have e (x : StateX) : Real.sqrt (sqMean (B s x))/η = η⁻¹ * Real.sqrt (globalV s.p x) := by
    rw [div_eq_inv_mul]
    rfl
  simp_rw [e]
  rw [Wmul s hw,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma row_average (hw : Admissible s W K D) {η : ℝ} (hη : 0 < η) :
    W (fun x => |rowError s η x|) ≤ squareError s +
      4*Hbudget s η (W (globalV s.p)) (W (R s (s.r-1))) +
      2*Real.sqrt (W (globalV s.p)) := by
  have pos (x : StateX) : 0 ≤ rowError s η x := by
    have := sqErr_pos s
    have := HErr_pos s hη x
    unfold rowError
    positivity
  simp_rw [fun x => abs_of_nonneg (pos x)]
  unfold rowError
  rw [Wadd s hw,Wadd s hw,Wconst s hw,Wmul s hw,Wmul s hw]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (H_average s hw hη) (by norm_num))) (mul_le_mul_of_nonneg_left
    (Wsqrt s hw _ (by intro x; unfold globalV sqMean mean; positivity)) (by norm_num))

variable [NeZero s.n]

lemma signed_average (hw : Admissible s W K D) {η : ℝ} (hη : 0 < η) :
    W (fun x => |signedError s η x|) ≤ entryError s +
      2*Hbudget s η (W (globalV s.p)) (W (R s (s.r-1))) +
      2*Real.sqrt (W (rowMax s)) := by
  have pos (x : StateX) : 0 ≤ signedError s η x := by
    have := HErr_pos s hη x
    unfold signedError entryError cost penalty
    positivity
  simp_rw [fun x => abs_of_nonneg (pos x)]
  unfold signedError
  rw [Wadd s hw,Wadd s hw,Wconst s hw,Wmul s hw,Wmul s hw]
  have hu (x : StateX) : 0 ≤ rowMax s x := by
    refine le_trans ?_ (le_sup' (fun i => rowV s.p i x) (mem_univ (0 : Fin s.n)))
    unfold rowV mean
    positivity
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (H_average s hw hη) (by norm_num))) (mul_le_mul_of_nonneg_left
    (Wsqrt s hw _ hu) (by norm_num))

open Parts.P19S2 (rootMax_attains roots)

lemma global_average (hw : Admissible s W K D) (hr : Regime s) :
    W (fun x => |globalError s x|) ≤ 8*LowerDegrees.gap s.r*W (R s (s.r-1)) +
      (8*LowerDegrees.gap s.r*((((s.r-1).choose 2:ℕ):ℝ)/s.n)^2 + squareError s) := by
  apply weighted_affine s hw
  intro x
  have hu : R s (s.r-1) x ≤ 1 := by
    rw [R,dif_pos (NeZero.pos s.n)]
    obtain ⟨p,e⟩ := rootMax_attains
      (fun y (t : Fin (s.r-1) → Fin s.n) => |U s (s.r-1) y (roots t)|) x
    rw [← e]
    exact LowerDegrees.unit s hr x _
  have hg := gap_pos hr.rank
  have hp := Rpos s (s.r-1) x
  let b : ℝ := (((s.r-1).choose 2:ℕ):ℝ)/s.n
  have hsq : (R s (s.r-1) x + b)^2 ≤ 2*(R s (s.r-1) x + b^2) := by
    nlinarith [sq_nonneg (R s (s.r-1) x - b)]
  change |4*LowerDegrees.gap s.r*(R s (s.r-1) x + b)^2 + squareError s| ≤ _
  rw [abs_of_nonneg (add_nonneg (by positivity) (sqErr_pos s))]
  change _ ≤ 8*LowerDegrees.gap s.r*R s (s.r-1) x + (8*LowerDegrees.gap s.r*b^2 + squareError s)
  linarith only [mul_le_mul_of_nonneg_left hsq hg.le]

end
end RHM.Correlation
