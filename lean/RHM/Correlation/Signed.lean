import RHM.Correlation.Estimate
namespace RHM.Correlation
open P12S1 Seats Parts.P20S2 Parts.P20S4 Codegree
variable (s : Parameters) [NeZero s.n]
local notation "A" => Fin s.n

theorem signed_concrete {k : ℕ} (hr : 2 ≤ s.r) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) {η : ℝ} (hη : 0 < η) (hp : η ≤ s.p) (hp' : s.p ≤ 1)
    (z : SimpleArr s.n s.d k s.r) (i j : A) (hij : i ≠ j)
    (σ M : ℝ) (hσ : |σ| = 1)
    (hm : ∀ l, mean (fun u => B s (family z.val z.property) l u ^ 2) ≤ M) :
    let x := family z.val z.property
    let c := 2*(↑(s.r-1):ℝ)*(1-s.p)
    (mean (w s x i) + mean (w s x j) + c) * (σ * B s x i j) -
      (((s.r:ℝ)*s.r+s.r + 2*cost s.r + 2*penalty s.r)/s.n + 2*Herror s x η + 2 * Real.sqrt M) ≤
    σ * (L (fun y => B s y i j) z / s.N) := by
  intro x c
  have hw := state_w_abs_le_one s x hq
  refine signed_entry_drift_lower hσ (incoming_le_sqrt_max hm _ (hw i) j)
    (incoming_le_sqrt_max hm _ (hw j) i) ?_
  have sym (a b : A) : B s x a b = B s x b a :=
    gram_symm (fun u t => centered s u t x) a b
  have eq : (mean (w s x i) + mean (w s x j) + c) * B s x i j -
      incoming s x i j - incoming s x j i =
      leftAct (K s x) (B s x) i j + rightAct (K s x) (B s x) i j + c * B s x i j := by
    rw [leftAct,rightAct]
    have he : (fun l => B s x l j) = B s x j := funext fun l => sym l j
    rw [he,K_split,K_split,← sym i j]
    unfold incoming
    ring
  change |_ - (_ - incoming s x i j - incoming s x j i)| ≤ _
  rw [eq]
  exact drift_concrete s hr hq hd hA hη hp hp' z i j hij

end RHM.Correlation
