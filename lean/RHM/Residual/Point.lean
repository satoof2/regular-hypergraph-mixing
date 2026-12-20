import RHM.Residual.Form
import RHM.Residual.Column
namespace RHM.Residual
open Finset Pairs Codegree
noncomputable section
lemma triangle {ι : Type} [Fintype ι] (f g : ι → ℝ) {a c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : c ≤ d)
    (h : ∑ i, f i^2 ≤ a^2 * ∑ i, g i^2) :
    ∑ i, (f i - c*g i)^2 ≤ (a+d)^2 * ∑ i, g i^2 := by
  have hg : 0 ≤ ∑ i, g i^2 := by positivity
  have l := sum_mul_sq_le_sq_mul_sq univ f g
  have b : -(a * ∑ i, g i^2) ≤ ∑ i, f i*g i := by
    nlinarith only [l,mul_le_mul_of_nonneg_right h hg,mul_nonneg ha hg]
  refine le_trans (b := (a+c)^2 * ∑ i, g i^2) ?_ (by gcongr)
  have e (i) : (f i - c*g i)^2 = f i^2 - 2*c*(f i*g i)+c^2*g i^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [h,mul_le_mul_of_nonneg_left b hc]

variable (s : Parameters)
def target := 2*(1-s.p)
def err (p : Pair s.n) := scaledLaplacian s.A s.N (paperKernel s) (psi s p) - target s • psi s p

lemma split_err (hs : Feasible s) (x : X s) (p : Pair s.n) :
    err s p x = Q (dev s x) (entry s x) p / s.n - (2*(1-s.p)/s.n)*psi s p x := by
  have hn := (sizes s hs).1
  have e (i j : Fin s.n) : column (dev s x) (entry s x) i j =
      column (w s x) (entry s x) i j - (1-s.p)*column (fun _ _ => 1) (entry s x) i j := by
    rw [column,column,column,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : i = k
    · subst k; simp
    simp [dev,h,sub_mul]
  have q : Q (dev s x) (entry s x) p = Q (w s x) (entry s x) p -
      (1-s.p)*Q (fun _ _ => 1) (entry s x) p := by
    simp only [Q,e]; ring
  rw [err,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,normalized_drift s hs,q,sub_div,
    mul_div_assoc,one s hs,target]
  field_simp
  ring

theorem point (hs : Feasible s) (x : X s) :
    ∑ p, err s p x ^ 2 ≤ (2*xi s x+2/s.n)^2 * ∑ p, psi s p x ^ 2 := by
  obtain ⟨hn,_⟩ := sizes s hs
  obtain ⟨hp,hl,hx,_⟩ := bounds s hs x
  simp_rw [split_err s hs]
  refine triangle _ _ (by positivity) (by positivity) (div_le_div_of_nonneg_right
    (by linarith : 2*(1-s.p) ≤ 2) (by positivity)) ?_
  exact pair_sq (entry s x) _ (by simp [entry]) (Pairs.symm s x) (dsymm s x) _
    (dev_le s x) (by positivity)

theorem norm (hs : Feasible s) (x : X s) :
    Real.sqrt (∑ p, err s p x ^ 2) ≤ (2*xi s x+2/s.n)*Real.sqrt (∑ p, psi s p x ^ 2) := by
  have hx := (bounds s hs x).2.2.1
  apply (Real.sqrt_le_iff).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,point s hs x⟩

end
end RHM.Residual
