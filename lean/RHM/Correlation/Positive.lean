import RHM.Correlation.Drift
namespace RHM.Correlation
open Finset Parts.P20S2 Codegree
noncomputable section
variable (s : Parameters)
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "Vtx" => Fin s.n

/-- Nonnegativity of one free-coordinate Dirichlet form, including collisions. -/
theorem free_coordinate_nonneg (x : State s.n s.r s.d) (b : Fin (s.r-1))
    (f : T → ℝ) :
    0 ≤ mean (fun a : T => f a * K s x (fun v => f (Function.update a b v)) (a b)) := by
  let D := fun a : T => mean fun v : Vtx => w s x (a b) v * f a ^ 2
  let E := fun a : T => mean fun v : Vtx => w s x (a b) v * f (Function.update a b v) ^ 2
  let C := fun a : T => mean fun v : Vtx => w s x (a b) v * (f a * f (Function.update a b v))
  have de : mean D = mean E := by
    have h := incoming_symm s x b (fun _ => 1) (fun a => f a ^ 2)
    simpa [D,E,mul_comm] using h.symm
  have hn : 0 ≤ mean (fun a : T => mean fun v : Vtx =>
      w s x (a b) v * (f a - f (Function.update a b v))^2) := by
    apply le_trans (show 0 ≤ mean (fun _ : T => (0:ℝ)) by simp [mean])
    apply mean_le_mean
    intro a
    apply le_trans (show 0 ≤ mean (fun _ : Vtx => (0:ℝ)) by simp [mean])
    apply mean_le_mean
    intro v
    exact mul_nonneg (by unfold w; positivity) (sq_nonneg _)
  have he : mean (fun a : T => mean fun v : Vtx =>
      w s x (a b) v * (f a - f (Function.update a b v))^2) =
      mean D + mean E - 2 * mean C := by
    have alg (a : T) (v : Vtx) :
        w s x (a b) v * (f a - f (Function.update a b v))^2 =
        w s x (a b) v * f a^2 + w s x (a b) v * f (Function.update a b v)^2 -
        2 * (w s x (a b) v * (f a * f (Function.update a b v))) := by ring
    simp_rw [alg,mean_sub,mean_add,mean_const_mul]
    rfl
  have ht : mean (fun a : T => f a * K s x (fun v => f (Function.update a b v)) (a b)) =
      mean D - mean C := by
    rw [← mean_sub]
    apply congrArg mean
    funext a
    have ek : K s x (fun v => f (Function.update a b v)) (a b) =
        mean (fun v : Vtx => w s x (a b) v *
          (f (Function.update a b (a b)) - f (Function.update a b v))) := by simp [K,mean]
    rw [ek]
    change _ = mean (fun v : Vtx => w s x (a b) v * f a^2) -
      mean (fun v : Vtx => w s x (a b) v * (f a * f (Function.update a b v)))
    rw [← mean_const_mul,← mean_sub]
    apply congrArg mean
    funext v
    simp only [Function.update_eq_self]
    ring
  rw [ht]
  rw [he] at hn
  linarith

/-- Sum of the free-coordinate generators as a linear map. -/
def freeOperator (x : State s.n s.r s.d) : (T → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun f a := ∑ b : Fin (s.r-1), K s x (fun v => f (Function.update a b v)) (a b)
  map_add' f g := by
    funext a
    simp only [Pi.add_apply,K,add_sub_add_comm,mul_add,sum_add_distrib,add_div]
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,K,← mul_sub,mul_left_comm,← mul_sum,← mul_div_assoc]
    simp only [RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring

theorem freeOperator_nonneg (x : State s.n s.r s.d) (f : T → ℝ) :
    0 ≤ inner f (freeOperator s x f) := by
  change 0 ≤ mean (fun a => f a * ∑ b, K s x (fun v => f (Function.update a b v)) (a b))
  simp only [mul_sum,mean_sum]
  exact sum_nonneg fun b _ => free_coordinate_nonneg s x b f

/-- The global B-H cross term is nonnegative without an H approximation. -/
theorem BH_nonneg (x : State s.n s.r s.d) :
    0 ≤ mean (fun i : Vtx => mean (fun j : Vtx => B s x i j * H s x i j)) := by
  exact mean_gram_mul_opGram_nonneg (fun i a => centered s i a x)
    (A := freeOperator s x) (freeOperator_nonneg s x)

/-- Global lower bound specialized to the actual B and H; positivity of H
is proved here, while the row-mean and square-expansion estimates are inputs. -/
theorem global_lower [NeZero s.n] (x : State s.n s.r s.d)
    {c M D ε : ℝ} (hc : 0 ≤ c) (hk : Poincare (K s x) c)
    (hm : ∀ i, |rowMean (B s x) i| ≤ M)
    (hD : 2 * mean (fun i : Vtx => mean (fun j : Vtx =>
      B s x i j * (leftAct (K s x) (B s x) i j + rightAct (K s x) (B s x) i j))) +
      4 * mean (fun i : Vtx => mean (fun j : Vtx => B s x i j * H s x i j)) - ε ≤ D) :
    4*c*sqMean (B s x) - 4*c*M^2 - ε ≤ D :=
  sqMean_drift_lower_of_rowMean_le hc hk
    (gram_symm (fun i a => centered s i a x)) (BH_nonneg s x) hm hD

end
end RHM.Correlation
