import RHM.Correlation.Collision
namespace RHM.Correlation
open Parts.P20S2 Codegree Finset
noncomputable section
variable (s : Parameters) [NeZero s.n]
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d

theorem slice_replace (x : X) (hd : s.d = s.q) (hq : 0 < s.q)
    {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p)
    (f g : A → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i j, |g i - g j| ≤ 1) :
    |inner f (K s x g) - (1-s.p) * (inner f g - mean f * mean g)| ≤
      Real.sqrt (sqMean (B s x)) / η + (s.n:ℝ)^(s.r-2) / s.q := by
  have h := replace_weight s x hd hq hη hp (fun i j => f i * (g i - g j))
    (by intro i j; rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hg i j)).trans (hf i))
    (by intro i; simp)
  have e (i : A) :
      mean (fun j => (w s x i j - (1-s.p)) * (f i * (g i - g j))) =
      f i * K s x g i - (1-s.p) * (f i * g i - mean g * f i) := by
    have t (j : A) : (w s x i j - (1-s.p)) * (f i * (g i - g j)) =
        f i * (w s x i j * (g i - g j)) - (1-s.p) * (f i * g i - f i * g j) := by ring
    simp_rw [t]
    rw [mean_sub,mean_const_mul,mean_const_mul,mean_sub,mean_const,mean_const_mul]
    simp only [mean,K,Fintype.card_fin]
    ring
  simp_rw [e] at h
  rw [mean_sub,mean_const_mul,mean_sub,mean_const_mul,mul_comm (mean g)] at h
  exact h

theorem incoming_collision {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (roots : Finset (Fin n)) (f g : (Fin m → Fin n) → Fin n → ℝ)
    (hf : ∀ a i, |f a i| ≤ 1) (hg : ∀ a i, |g a i| ≤ 1)
    {R : ℝ} (hr : 0 ≤ R) (dev : ∀ a, Parts.P23S2.Good roots a → |mean (g a)| ≤ R) :
    |mean (fun a => mean (f a) * mean (g a))| ≤
      R + ((m.choose 2 + m * roots.card : ℕ) : ℝ) / n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have unit (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) : |mean v| ≤ 1 :=
    (abs_mean_le _).trans ((mean_le_mean hv).trans_eq (mean_const _))
  have b (a) : |mean (f a) * mean (g a)| ≤ |mean (g a)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (unit _ (hf a))
  simpa only [mul_one] using collisions hn hm roots _ hr zero_le_one
    (fun a h => (b a).trans (dev a h)) (fun a => (b a).trans (unit _ (hg a)))
end
end RHM.Correlation
