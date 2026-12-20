import RHM.Parts.P18S1
import RHM.Parts.P18S2

/-! Vertex comparison for the degree-q chain (after complementing if necessary). -/
namespace RHM.Vertex
open Finset Parts.P18S1 Parts.P18S2 Codegree P17S1
noncomputable section
variable (s : Parameters) (x : State s.n s.r s.d)

def c (r : ℕ) : ℝ := 1 / (4 * r)

lemma c_pos {r : ℕ} (hr : 2 ≤ r) : 0 < c r := by
  have : 0 < r := by omega
  unfold c
  positivity

lemma large_row (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2) (i : Fin s.n) :
    c s.r ≤ mean (dist s x i) := by
  apply le_trans _ (dist_row s x hd hq hr hn i)
  have : 0 < s.r := by omega
  unfold c
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The row threshold depends only on r. -/
theorem row_lower (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2)
    (hsize : 2 * ((s.r-1:ℕ):ℝ) ≤ c s.r * s.n) (i : Fin s.n) :
    c s.r / 2 ≤ mean (w s x i) := by
  have h := large_row s x hd hq hr hn hp i
  rw [show dist s x i = fun j => w s x i j + corr s x i j from
    funext (split_dist s x i), avg_add,corr_avg s x hd hq] at h
  have t : ((s.r-1:ℕ):ℝ) / s.n ≤ c s.r / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma small_corr (hq : 0 < s.q) (hr : 2 ≤ s.r) (hn : 0 < s.n)
    {η : ℝ} (hp : η ≤ s.p)
    (hsize : 8 * ((s.r-1).factorial : ℝ) ≤ c s.r * η * s.n) (i j : Fin s.n) :
    corr s x i j ≤ c s.r / 8 := by
  apply le_trans (corr_bound s x hr i j)
  have hc := c_pos hr
  have t := hsize.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hc.le) (Nat.cast_nonneg s.n))
  have e : s.p * s.n = ((s.r-1).factorial : ℝ) * s.q / (s.n:ℝ)^(s.r-2) := by
    unfold Parameters.p
    rw [show s.r - 1 = s.r - 2 + 1 by omega,pow_succ]
    field_simp; ring
  rw [mul_assoc,e,← mul_div_assoc,le_div_iff₀ (by positivity)] at t
  have hf : (0:ℝ) < (s.r-1).factorial := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  apply le_of_mul_le_mul_left _ hf
  linarith

lemma w_symm (i j : Fin s.n) : w s x i j = w s x j i := by
  by_cases h : i = j
  · subst j; rfl
  unfold w
  rw [state_hLink_symm x h]

lemma relay (hd : s.d = s.q) (hn : 0 < s.n)
    (hrow : ∀ i, c s.r ≤ mean (dist s x i))
    (hsmall : ∀ i j, corr s x i j ≤ c s.r / 8) :
    RelayCondition (w s x) (c s.r / 8) (c s.r / 2) := by
  intro i j _
  by_cases h : c s.r / 8 ≤ w s x i j
  · exact Or.inl h
  right
  have hc : 0 ≤ c s.r := by unfold c; positivity
  let D := univ.filter fun l => c s.r / 8 ≤ w s x i l ∧ c s.r / 8 ≤ w s x l j
  have a : dist s x i j ≤ c s.r / 4 := by
    rw [split_dist]
    linarith [hsmall i j]
  have b (l : Fin s.n) : dist s x i l ≤ c s.r / 2 + (if l ∈ D then (1:ℝ) else 0) := by
    by_cases e : c s.r / 2 ≤ dist s x i l
    · have f : l ∈ D := by
        simp only [D,mem_filter,mem_univ,true_and]
        constructor
        · linarith [split_dist s x i l,hsmall i l]
        · rw [w_symm s x l j]
          linarith [triangle s x i l j,split_dist s x j l,hsmall j l]
      rw [if_pos f]
      linarith [dist_le s x hd i l]
    split <;> linarith
  have t := (hrow i).trans (avg_mono b)
  rw [avg_add (fun _ => c s.r / 2) (fun l => if l ∈ D then (1:ℝ) else 0),
    avg_const hn] at t
  have v : c s.r / 2 ≤ mean (fun l => if l ∈ D then (1:ℝ) else 0) := by linarith
  simp only [mean,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    mul_one,Fintype.card_fin] at v
  rw [Fintype.card_fin]
  exact (le_div_iff₀ (by positivity)).mp v

/-- Equation (poin). Only the vertex threshold depends on the interior parameter. -/
theorem poin (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2) {η : ℝ} (_hη : 0 < η) (hηp : η ≤ s.p)
    (hsize : 8 * ((s.r-1).factorial : ℝ) ≤ c s.r * η * s.n) (u : Fin s.n → ℝ) :
    (c s.r / 2) * (c s.r / 8) / (c s.r / 2 + 4) * variance u ≤
      inner u (K s x u) := by
  letI : Nonempty (Fin s.n) := ⟨⟨0,hn⟩⟩
  have hc := c_pos hr
  have h := relay s x hd hn (large_row s x hd hq hr hn hp)
    (small_corr s x hq hr hn hηp hsize)
  rw [show K s x u = vertexOp (w s x) u by
    funext i
    simp only [K,vertexOp,Fintype.card_fin]]
  exact
    poincare_of_relay (w s x) u (by positivity) (by positivity)
      (fun i j => by unfold w; positivity) (w_symm s x) h

end
end RHM.Vertex
