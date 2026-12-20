import RHM.Parts.P28S3
namespace RHM.Residual
open Finset Pairs
variable {n : ℕ}
lemma column_sq (t : Finset (Fin n)) (u : Fin n → ℝ) (b : Fin n → Fin n → ℝ)
    (hb : ∀ i j, b i j = b j i) (a : ℝ) (ha : ∀ i j, |b i j| ≤ a) (hn : 0 < (n:ℝ)) :
    (∑ i ∈ t, (∑ k ∈ t, b i k * (u i - u k))^2) ≤
      ((n:ℝ)*a)^2 * ∑ i ∈ t, u i ^ 2 := by
  let v i := ∑ k ∈ t, b i k * (u i - u k)
  have dbl (f g : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (h : ∀ i j, w i j = w j i) :
      2*(∑ i ∈ t, f i * ∑ j ∈ t, w i j * (g i - g j)) =
      ∑ i ∈ t, ∑ j ∈ t, (f i-f j)*(w i j*(g i-g j)) := by
    rw [two_mul]
    simp only [mul_sum]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [h j i]; ring
  have bd (f : Fin n → ℝ) : (∑ i ∈ t, ∑ j ∈ t, (f i-f j)^2) ≤
      2*n*∑ i ∈ t, f i^2 := by
    have e := dbl f f (fun _ _ => 1) (fun _ _ => rfl)
    simp only [one_mul,← sq] at e
    rw [← e,mul_assoc]
    have l := Pairs.compare t f (fun _ _ => 1) 1 zero_le_one (fun _ _ => rfl) (fun _ _ => le_rfl)
    simp only [one_mul,mul_one] at l
    exact mul_le_mul_of_nonneg_left l (by norm_num)
  have l : 2*(n:ℝ)*(∑ i ∈ t, ∑ j ∈ t, (v i-v j)*(b i j*(u i-u j))) ≤
      (∑ i ∈ t, ∑ j ∈ t, (v i-v j)^2) + ((n:ℝ)*a)^2*(∑ i ∈ t, ∑ j ∈ t, (u i-u j)^2) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h := sq_le_sq.mpr ((ha i j).trans (le_abs_self a))
    nlinarith only [sq_nonneg ((v i-v j)-n*b i j*(u i-u j)),
      mul_le_mul_of_nonneg_left h (sq_nonneg ((n:ℝ)*(u i-u j)))]
  rw [← dbl v u b hb] at l
  have e : (∑ i ∈ t, v i * ∑ j ∈ t, b i j * (u i-u j)) = ∑ i ∈ t, v i^2 :=
    sum_congr rfl fun i _ => (sq (v i)).symm
  rw [e] at l
  apply le_of_mul_le_mul_left _ hn
  change _ * (∑ i ∈ t, v i^2) ≤ _
  linarith only [l,bd v,mul_le_mul_of_nonneg_left (bd u) (sq_nonneg ((n:ℝ)*a))]

lemma pair_sq (u b : Fin n → Fin n → ℝ) (hd : ∀ i, u i i = 0) (he : ∀ i j, u i j = u j i)
    (hb : ∀ i j, b i j = b j i) (a : ℝ) (ha : ∀ i j, |b i j| ≤ a) (hn : 0 < (n:ℝ)) :
    (∑ p : Pair n, (Q b u p / n)^2) ≤ (2*a)^2 * ∑ p : Pair n, u p.val.1 p.val.2 ^ 2 := by
  let F i j := if i = j then (0:ℝ) else (column b u i j)^2
  have l : (∑ i, ∑ j, F i j) ≤ ((n:ℝ)*a)^2 * ∑ i, ∑ j, u i j^2 := by
    rw [sum_comm,sum_comm (f := fun i j => u i j ^ 2),mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => u i j ^ 2) (mem_univ j)]
    simp only [show F j j = 0 by simp [F],hd,zero_add,zero_pow (by decide : 2 ≠ 0)]
    refine le_trans (le_of_eq ?_) (column_sq (univ.erase j) (fun i => u i j) b hb a ha hn)
    exact sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
  have e := ordered (fun i j => u i j ^ 2) (by simp [hd])
  dsimp only at e
  rw [← ordered F (by simp [F]),← e] at l
  have d : (∑ p : Pair n, (u p.val.1 p.val.2 ^ 2 + u p.val.2 p.val.1 ^ 2)) =
      2 * ∑ p : Pair n, u p.val.1 p.val.2 ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by rw [he p.val.2 p.val.1,two_mul]
  rw [d] at l
  simp only [div_pow,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  simp only [F,if_neg (ne_of_lt p.property),if_neg (ne_of_lt p.property).symm,Q]
  nlinarith [sq_nonneg (column b u p.val.1 p.val.2 - column b u p.val.2 p.val.1)]
end RHM.Residual
