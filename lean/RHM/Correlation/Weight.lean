import RHM.Correlation.Assemble
import RHM.Patterns

namespace RHM.Correlation
open Finset Classical Filter Parts.P19S1 LowerDegrees
noncomputable section

/-- Off-diagonal maximum, with a zero diagonal so the finite set is nonempty. -/
def peakB (s : Parameters) (x : State s.n s.r s.d) : ℝ :=
  if hn : 0 < s.n then
    letI : NeZero s.n := ⟨hn.ne'⟩
    univ.sup' univ_nonempty (fun t : Fin s.n × Fin s.n =>
      if t.1 = t.2 then 0 else |B s x t.1 t.2|)
  else 0

lemma peakB_nonneg (s : Parameters) (x : State s.n s.r s.d) : 0 ≤ peakB s x := by
  unfold peakB
  split_ifs with hn
  · letI : NeZero s.n := ⟨hn.ne'⟩
    apply le_trans (show 0 ≤ (if (0 : Fin s.n) = 0 then 0 else |B s x 0 0|) by simp)
    exact le_sup' (fun t : Fin s.n × Fin s.n => if t.1 = t.2 then (0:ℝ) else |B s x t.1 t.2|) (mem_univ ((0 : Fin s.n),(0 : Fin s.n)))
  · exact le_rfl

/-- Actual statewise transfer; the diagonal is excluded on both sides. -/
theorem xi_le_peakB (s : Parameters) (x : State s.n s.r s.d)
    (hn : 0 < s.n) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) :
    Patterns.xi s x ≤ peakB s x / η + (s.n:ℝ)^(s.r-2)/s.q := by
  letI : NeZero s.n := ⟨hn.ne'⟩
  rw [Patterns.xi, dif_pos hn]
  apply sup'_le
  intro t _
  by_cases ht : t.1 = t.2
  · simp only [if_pos ht]
    exact add_nonneg (div_nonneg (peakB_nonneg s x) hη.le) (by positivity)
  · rw [if_neg ht]
    refine (weight s x hd hq hη hp ht).trans (add_le_add_right ?_ _)
    apply div_le_div_of_nonneg_right _ hη.le
    unfold peakB
    rw [dif_pos hn]
    simpa only [if_neg ht] using
      (le_sup' (fun t : Fin s.n × Fin s.n => if t.1 = t.2 then 0 else |B s x t.1 t.2|)
        (mem_univ t))

/-- Affine statewise bounds survive any admissible law. -/
lemma weighted_affine (s : Parameters) {W : (State s.n s.r s.d → ℝ) → ℝ}
    {K D : ℝ} (hw : Admissible s W K D)
    (F G : State s.n s.r s.d → ℝ) (c e : ℝ)
    (h : ∀ x, F x ≤ c * G x + e) : W F ≤ c * W G + e := by
  obtain ⟨I,inst,μ,v,f,hμ,hp,eq⟩ := represent s hw
  rw [eq F,eq G]
  unfold Parts.P21S2.wavg
  have hsum := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (f i)) (mul_nonneg (hμ i) (sq_nonneg (v i)))
  have heq : (∑ i, μ i * v i^2 * (c * G (f i) + e)) =
      c * (∑ i, μ i * v i^2 * G (f i)) + e * (∑ i, μ i * v i^2) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [heq] at hsum
  apply (div_le_div_of_nonneg_right hsum hp.le).trans_eq
  field_simp

/-- The missing concrete maximum-to-law transfer, with no drift assumptions. -/
theorem weighted_xi_le (s : Parameters) {W : (State s.n s.r s.d → ℝ) → ℝ}
    {K D : ℝ} (hw : Admissible s W K D)
    (hn : 0 < s.n) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) :
    W (Patterns.xi s) ≤ W (peakB s) / η + (s.n:ℝ)^(s.r-2)/s.q := by
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using
    weighted_affine s hw (Patterns.xi s) (peakB s) (1/η) ((s.n:ℝ)^(s.r-2)/s.q)
      (fun x => by simpa only [one_div,div_eq_mul_inv,mul_comm, mul_one] using xi_le_peakB s x hn hd hq hη hp)

/-- Convert the collision remainder to an explicit O(1/n) interior bound. -/
theorem collision_ratio_le (s : Parameters) (hr : 2 ≤ s.r) (hn : 0 < s.n)
    (hq : 0 < s.q) {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) :
    (s.n:ℝ)^(s.r-2)/s.q ≤ ((s.r-1).factorial:ℝ)/η/s.n := by
  have hnR : (0:ℝ) < s.n := by exact_mod_cast hn
  have hqR : (0:ℝ) < s.q := by exact_mod_cast hq
  have hex : s.r-1 = (s.r-2)+1 := by omega
  have hp' : η * ((s.n:ℝ)^(s.r-2) * s.n) ≤ ((s.r-1).factorial:ℝ)*s.q := by
    have h := (le_div_iff₀ (pow_pos hnR (s.r-1))).mp hp
    simpa only [hex,pow_succ] using h
  apply (div_le_iff₀ hqR).mpr
  have ht : ((s.r-1).factorial:ℝ)/η/s.n * s.q =
      (((s.r-1).factorial:ℝ)*s.q)/(η*s.n) := by ring
  rw [ht]
  apply (le_div_iff₀ (mul_pos hη hnR)).mpr
  nlinarith only [hp']

/-- Concrete ticket-21 input from convergence of the actual correlation maximum.
Only the three drift stages producing hB remain to be supplied. -/
theorem xi_zero (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (State (P n).n (P n).r (P n).d → ℝ) → ℝ)
    (K D η : ℝ) (hη : 0 < η)
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧
      (P n).d = (P n).q ∧ 0 < (P n).q ∧ η ≤ (P n).p)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (W n) K D)
    (hB : Tendsto (fun n => W n (peakB (P n))) atTop (nhds 0)) :
    Tendsto (fun n => W n (Patterns.xi (P n))) atTop (nhds 0) := by
  have he : Tendsto (fun n : ℕ => ((r-1).factorial:ℝ)/η/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply weight_zero (1/η) hB he
  filter_upwards [hu,hw,eventually_ge_atTop 1] with n u v hn
  obtain ⟨en,er,hd,hq,hp⟩ := u
  have hn' : 0 < (P n).n := by omega
  refine ⟨Wpos _ v (Patterns.xi_nonneg _),?_⟩
  have hb := weighted_xi_le (P n) v hn' hd hq hη hp
  have hc := collision_ratio_le (P n) (by omega) hn' hq hη hp
  rw [en,er] at hc hb
  have ht := hb.trans (add_le_add_left hc (W n (peakB (P n))/η))
  simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using ht

end
end RHM.Correlation
