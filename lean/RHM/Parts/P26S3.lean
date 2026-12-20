import RHM.Squares
import RHM.Parts.P26S2

namespace RHM.Parts.P26S3
open RHM.Seats RHM.Squares
noncomputable section
variable {n q k r : ℕ}

/-- Finite error; its convergence is an external input. -/
def error (N S K p a errM : ℝ) : ℝ :=
  (1-p)*a + 2*errM/(N*S) + 2*(1+K)/N

/-- Seat and shared are required only below the inclusive J threshold. -/
theorem normalized_lower (f : State n r q → ℝ)
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hn : 3+r*r+4*r ≤ n)
    (hN : 0 < N n q) (hS : 0 < S (k := k) f)
    {p a errM : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1/2)
    (ha : 0 ≤ a) (he : 0 ≤ errM)
    (seat : J (N n q) f hN hS ≤ 4*(r : ℝ)+4 →
      (1-p)^2-a ≤ 2*Z₀ (k := k) f/(N n q*S (k := k) f))
    (shared : J (N n q) f hN hS ≤ 4*(r : ℝ)+4 →
      -(p*Z₀ (k := k) f)-errM ≤ M (k := k) f) :
    (1-p)^3-error (N n q) (S (k := k) f) (Squares.K r q) p a errM ≤
      2*inner (L (k := k) f) (L (k := k) f)/(N n q*S (k := k) f) := by
  by_cases hj : J (N n q) f hN hS ≤ 4*(r : ℝ)+4
  · have h := P26S2.gap_lower_of_expand_seat_shared hN hS (show p ≤ 1 by linarith)
      (seat hj) (Squares.expand f hr hN hS) (Squares.J_nonneg f hN hS) (shared hj)
    unfold error
    linarith
  · have h := Squares.largeJ f hr hq hn hN hS (lt_of_not_ge hj) hp0
    have hk : 0 ≤ Squares.K r q := by unfold Squares.K; positivity
    have herr : 0 ≤ error (N n q) (S (k := k) f) (Squares.K r q) p a errM := by
      unfold error
      exact add_nonneg (add_nonneg (mul_nonneg (by linarith) ha)
        (div_nonneg (by positivity) (le_of_lt (mul_pos hN hS))))
        (div_nonneg (by positivity) (le_of_lt hN))
    linarith

/-- Denominator clearing for 30-4; apply to normalized_lower. -/
theorem energy_lower_of_error_le {N S L p E δ : ℝ}
    (hN : 0 < N) (hS : 0 < S)
    (h : (1-p)^3-E ≤ 2*L/(N*S)) (he : E ≤ δ) :
    ((1-p)^3-δ)*N*S ≤ 2*L := by
  have hh : (1-p)^3-δ ≤ 2*L/(N*S) := by linarith
  have := (le_div_iff₀ (mul_pos hN hS)).mp hh
  nlinarith only [this]
end
end RHM.Parts.P26S3
