import RHM.Parts.P26S3
import RHM.Parts.P30S4
namespace RHM.GapLower
open Seats Squares Parts
noncomputable section
structure Inputs (s : Parameters) (k : ℕ) (a b : ℝ) : Prop where
  small : s.d = s.q
  hr : 2 ≤ s.r
  hq : 1 ≤ s.d
  hn : 3+s.r*s.r+4*s.r ≤ s.n
  hN : 0 < N s.n s.d
  hp0 : 0 ≤ s.p
  hp : s.p ≤ 1/2
  ha : 0 ≤ a
  hb : 0 ≤ b
  seat : ∀ (f : State s.n s.r s.d → ℝ) (hS : 0 < S (k := k) f),
    J (N s.n s.d) f hN hS ≤ 4*(s.r : ℝ)+4 →
    (1-s.p)^2-a ≤ 2*Z₀ (k := k) f/(N s.n s.d*S (k := k) f)
  shared : ∀ (f : State s.n s.r s.d → ℝ) (hS : 0 < S (k := k) f),
    J (N s.n s.d) f hN hS ≤ 4*(s.r : ℝ)+4 →
    -(s.p*Z₀ (k := k) f)-b*(N s.n s.d*S (k := k) f)/2 ≤ M (k := k) f

def remainder (s : Parameters) : ℝ := 2*(1+Squares.K s.r s.d)/N s.n s.d

/-- The elementary remainder has a degree-independent numerator. -/
theorem remainder_le {s : Parameters} (hn : 0 < s.n) (hd : 1 ≤ s.d) :
    remainder s ≤ (2*(3+(s.r : ℝ)*s.r)+8*s.r)/(s.n : ℝ) := by
  have hn' : (0 : ℝ) < s.n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ s.d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < s.d := by linarith
  unfold remainder Squares.K Squares.N
  apply (div_le_div_iff₀ (mul_pos hn' hd0) hn').2
  have hh : 0 ≤ (3+(s.r : ℝ)*s.r)*((s.d : ℝ)-1) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [mul_nonneg hn'.le hh]

/-- Three equal budgets suffice; no test function occurs in them. -/
theorem budget_thirds {s : Parameters} {a b τ : ℝ}
    (ha : a ≤ τ/3) (hb : b ≤ τ/3) (hc : remainder s ≤ τ/3) :
    a+b+remainder s ≤ τ := by linarith

theorem lower {s : Parameters} {k : ℕ} {a b τ : ℝ}
    (h : Inputs s k a b) (budget : a+b+remainder s ≤ τ) :
    P30S4.Lower s k ((1-s.p)^3-τ) := by
  intro f hS
  have he : 0 ≤ b*(N s.n s.d*S (k := k) f)/2 :=
    div_nonneg (mul_nonneg h.hb (le_of_lt (mul_pos h.hN hS))) (by norm_num)
  have hn := P26S3.normalized_lower f h.hr h.hq h.hn h.hN hS
    h.hp0 h.hp h.ha he (h.seat f hS) (h.shared f hS)
  have herr : P26S3.error (N s.n s.d) (S (k := k) f)
      (Squares.K s.r s.d) s.p a (b*(N s.n s.d*S (k := k) f)/2) ≤ τ := by
    have cancel : 2*(b*(N s.n s.d*S (k := k) f)/2)/(N s.n s.d*S (k := k) f) = b := by
      field_simp [ne_of_gt h.hN, ne_of_gt hS]
    rw [P26S3.error, cancel]
    have := mul_nonneg h.hp0 h.ha
    dsimp [remainder] at budget
    nlinarith
  have res := P26S3.energy_lower_of_error_le h.hN hS hn herr
  have eqN : (s.N : ℝ) = N s.n s.d := by
    simp [Parameters.N, Squares.N, h.small]
  simpa only [eqN] using res

/-- Interior uniformity: the threshold precedes the parameter and function. -/
theorem uniform {ι : Type*} (s : ι → Parameters) (k : ι → ℕ)
    (admissible : ι → Prop) (a b : ι → ℝ)
    (inputs : ∀ i, admissible i → Inputs (s i) (k i) (a i) (b i))
    (vanish : ∀ τ : ℝ, 0 < τ → ∃ n₀ : ℕ, ∀ i,
      admissible i → n₀ ≤ (s i).n → a i+b i+remainder (s i) ≤ τ) :
    ∀ τ : ℝ, 0 < τ → ∃ n₀ : ℕ, ∀ i, admissible i → n₀ ≤ (s i).n →
      P30S4.Lower (s i) (k i) ((1-(s i).p)^3-τ) := by
  intro τ hτ
  obtain ⟨n₀, hn⟩ := vanish τ hτ
  exact ⟨n₀, fun i hi hn' => lower (inputs i hi) (hn i hi hn')⟩

/-- Sparse sequence interface; convergence of the envelopes remains explicit. -/
theorem sequence (s : ℕ → Parameters) (k : ℕ → ℕ) (a b : ℕ → ℝ)
    (inputs : ∀ i, Inputs (s i) (k i) (a i) (b i))
    (vanish : ∀ τ : ℝ, 0 < τ → ∃ i₀ : ℕ, ∀ i, i₀ ≤ i →
      a i+b i+remainder (s i) ≤ τ) :
    ∀ τ : ℝ, 0 < τ → ∃ i₀ : ℕ, ∀ i, i₀ ≤ i →
      P30S4.Lower (s i) (k i) ((1-(s i).p)^3-τ) := by
  intro τ hτ
  obtain ⟨i₀, hn⟩ := vanish τ hτ
  exact ⟨i₀, fun i hi => lower (inputs i) (hn i hi)⟩
end
end RHM.GapLower
