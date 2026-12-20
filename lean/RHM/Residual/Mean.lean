import RHM.Residual.Point
namespace RHM.Residual
open Finset Pairs P12S1
noncomputable section
variable (s : Parameters)
def ratio := (∑ p, inner (err s p) (err s p)) / H₀ s
def W (f : X s → ℝ) := mean (fun x => (∑ p, psi s p x ^ 2)*f x) / H₀ s

lemma ratio_nonneg (hs : Feasible s) : 0 ≤ ratio s := by
  unfold ratio inner mean
  exact div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
    mul_self_nonneg _) (by positivity)) (mass_pos s hs).le

theorem average (hs : Feasible s) :
    ratio s ≤ 8*W s (fun x => xi s x ^ 2) + 8/(s.n:ℝ)^2 := by
  have hm := mass_pos s hs
  unfold ratio W
  rw [← mul_div_assoc,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne',mass_eq]
  unfold inner mean
  rw [← sum_div,sum_comm,← mul_div_assoc,← mul_div_assoc,← add_div,
    mul_sum,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  simp only [← sq]
  refine (point s hs x).trans ?_
  have b : (2*xi s x+2/s.n)^2 ≤ 8*xi s x^2+8/(s.n:ℝ)^2 := by
    simp only [div_eq_mul_inv,← inv_pow]
    nlinarith [sq_nonneg (xi s x - (s.n:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

theorem linear (hs : Feasible s) :
    ratio s ≤ 8*W s (xi s) + 8/(s.n:ℝ)^2 := by
  refine (average s hs).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  unfold W mean
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (mass_pos s hs).le
  change xi s x ^ 2 ≤ xi s x
  rw [sq]
  exact mul_le_of_le_one_right (bounds s hs x).2.2.1 (bounds s hs x).2.2.2

def expectation := Observables.law (seatPsi (reduced s) (k := s.N / s.r))
  (fun z => xi (reduced s) (family z.val z.property))

lemma transfer (hs : Feasible s) : expectation s = W (reduced s) (xi (reduced s)) := by
  have hf := reduced_feasible s hs
  obtain ⟨x,_,_⟩ := hf.two_states
  have hr : 0 < (reduced s).r := by have := hf.uniformity; omega
  have hk : s.N / s.r * (reduced s).r = (reduced s).n * (reduced s).d := by
    have e := state_edge_count x hr
    change x.val.card = s.N / s.r at e
    rw [← e]
    exact state_edge_count_mul x
  rw [expectation,Observables.law,Observables.mass,W,mass_eq]
  congr 1
  · simp only [← sum_mul]
    exact mean_family hr hk (fun y => (∑ p, psi (reduced s) p y ^ 2)*xi (reduced s) y)
  · exact mean_family hr hk (fun y => ∑ p, psi (reduced s) p y ^ 2)

end
end RHM.Residual
