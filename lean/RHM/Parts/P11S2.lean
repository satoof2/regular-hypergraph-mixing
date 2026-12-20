import Mathlib.Tactic

/-! Balanced allocation of the link degrees in the connectivity induction. -/
namespace RHM

/-- A sorted width-one degree vector: the first `t` entries have degree `s+1`. -/
def sortedDegree (s t : ℕ) (i : Fin h) : ℕ := s + if i.val < t then 1 else 0

/-- Allocate `h*q+u` units evenly, giving the first `u` entries the extra unit. -/
def balancedAllocation (q u : ℕ) (i : Fin h) : ℕ :=
  q + if i.val < u then 1 else 0

/-- The quotient/remainder pairs supplied by the parent. -/
structure BalancedData (h s t q u : ℕ) : Prop where
  hpos : 0 < h
  t_le : t ≤ h
  u_lt : u < h
  total_le : h * q + u ≤ h * s + t

private theorem quotient_le {h s t q u : ℕ} (hd : BalancedData h s t q u) : q ≤ s + 1 := by
  by_contra hn
  have hq : s + 2 ≤ q := by omega
  have hm := Nat.mul_le_mul_left h hq
  have hp : h * (s + 2) = h * s + 2 * h := by ring
  rw [hp] at hm
  have ht := hd.total_le
  have hh := hd.hpos
  have hu := hd.u_lt
  have htl := hd.t_le
  omega

private theorem remainder_le {h s t q u : ℕ} (hd : BalancedData h s t q u)
    (heq : q = s) : u ≤ t := by
  subst q
  have ht := hd.total_le
  omega

private theorem top_case {h s t q u : ℕ} (hd : BalancedData h s t q u)
    (heq : q = s + 1) : u = 0 ∧ t = h := by
  subst q
  have ht := hd.total_le
  have htl := hd.t_le
  have hp : h * (s + 1) = h * s + h := by ring
  rw [hp] at ht
  omega

/-- Every allocated degree is at most its prescribed degree. -/
theorem balancedAllocation_le_sortedDegree {h s t q u : ℕ}
    (hd : BalancedData h s t q u) (i : Fin h) :
    balancedAllocation q u i ≤ sortedDegree s t i := by
  have hq := quotient_le hd
  have hu := remainder_le hd
  have htop := top_case hd
  unfold balancedAllocation sortedDegree
  split_ifs with hi ht
  · omega
  · by_cases heq : q = s
    · have := hu heq
      omega
    · by_cases heq : q = s + 1
      · have := htop heq
        omega
      · omega
  · by_cases heq : q = s + 1
    · have := htop heq
      omega
    · omega
  · omega

/-- The residual degree vector has width at most one. -/
theorem balancedResidual_width {h s t q u : ℕ}
    (hd : BalancedData h s t q u) (i j : Fin h) :
    sortedDegree s t i - balancedAllocation q u i ≤
      sortedDegree s t j - balancedAllocation q u j + 1 := by
  have hq := quotient_le hd
  have hi := balancedAllocation_le_sortedDegree hd i
  have hj := balancedAllocation_le_sortedDegree hd j
  have hu := remainder_le hd
  have htop := top_case hd
  by_cases heq : q = s + 1
  · have ⟨hu0, ht⟩ := htop heq
    unfold balancedAllocation sortedDegree at *
    split_ifs at * <;> omega
  · unfold balancedAllocation sortedDegree at *
    split_ifs at * <;> omega

end RHM
