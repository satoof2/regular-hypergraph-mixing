import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Data.Nat.Choose.Basic

/-! Shared finite conventions. No mixing or spectral theorem is assumed here. -/
namespace RHM

abbrev Edge (n r : ℕ) := {e : Finset (Fin n) // e.card = r}
abbrev State (n r d : ℕ) :=
  {h : Finset (Edge n r) // ∀ v : Fin n, (h.filter (fun e => v ∈ e.val)).card = d}

/-- Unordered edge pair, with a selected vertex on each edge. -/
abbrev Proposal (n r d : ℕ) (h : State n r d) :=
  {s : Finset (Edge n r × Fin n) // s.card = 2 ∧
    (∀ a ∈ s, a.1 ∈ h.val ∧ a.2 ∈ a.1.val) ∧
    ∀ a ∈ s, ∀ b ∈ s, a.1 = b.1 → a = b}

abbrev Observable (Ω : Type*) := Ω → ℝ
abbrev Kernel (Ω : Type*) := Ω → Ω → ℝ

noncomputable section
variable {Ω : Type*} [Fintype Ω]

def mean (f : Observable Ω) : ℝ := (∑ x, f x) / Fintype.card Ω
def inner (f g : Observable Ω) : ℝ := mean (fun x => f x * g x)
def variance (f : Observable Ω) : ℝ := inner (fun x => f x - mean f) (fun x => f x - mean f)
def applyKernel (P : Kernel Ω) (f : Observable Ω) : Observable Ω :=
  fun x => ∑ y, P x y * f y
/-- Positive-sign convention; positivity requires a reversible Markov kernel. -/
def laplacian (A : ℝ) (P : Kernel Ω) (f : Observable Ω) : Observable Ω :=
  fun x => A * (f x - applyKernel P f x)
def scaledLaplacian (A N : ℝ) (P : Kernel Ω) (f : Observable Ω) : Observable Ω :=
  fun x => laplacian A P f x / N
def tv (μ ν : Observable Ω) : ℝ := (∑ x, |μ x - ν x|) / 2
def uniform : Observable Ω := fun _ => 1 / Fintype.card Ω

structure IsMarkov (P : Kernel Ω) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

def IsReversibleUniform (P : Kernel Ω) : Prop := ∀ x y, P x y = P y x
/-- Rayleigh definition; equivalence to 1-λ₂ is a later theorem.
On empty admissible sets this uses the real sInf convention. -/
def gap (P : Kernel Ω) : ℝ :=
  sInf {a : ℝ | ∃ f : Observable Ω, mean f = 0 ∧ inner f f = 1 ∧
    a = inner f (laplacian 1 P f)}

structure Parameters where
  n : ℕ
  r : ℕ
  d : ℕ

def Parameters.D (s : Parameters) : ℕ := Nat.choose (s.n - 1) (s.r - 1)
def Parameters.q (s : Parameters) : ℕ := min s.d (s.D - s.d)
def Parameters.N (s : Parameters) : ℕ := s.n * s.q
def Parameters.m (s : Parameters) : ℝ := (s.n : ℝ) * s.d / s.r
def Parameters.k (s : Parameters) : ℝ := (s.N : ℝ) / s.r
def Parameters.A (s : Parameters) : ℝ := (s.r : ℝ)^2 * s.m * (s.m - 1)
def Parameters.p (s : Parameters) : ℝ :=
  (Nat.factorial (s.r - 1) : ℝ) * s.q / (s.n : ℝ)^(s.r - 1)

structure Feasible (s : Parameters) : Prop where
  uniformity : 2 ≤ s.r
  degree_bound : s.d ≤ s.D
  two_states : ∃ x y : State s.n s.r s.d, x ≠ y

/-- Fixed r and arbitrary feasible degree at every index; n tends to infinity. -/
structure AsymptoticFamily (r : ℕ) where
  params : ℕ → Parameters
  fixed_r : ∀ i, (params i).r = r
  feasible : ∀ i, Feasible (params i)
  grows : Filter.Tendsto (fun i => (params i).n) Filter.atTop Filter.atTop

@[simp] theorem tv_self (μ : Observable Ω) : tv μ μ = 0 := by
  simp [tv]
@[simp] theorem laplacian_zero (A : ℝ) (P : Kernel Ω) :
    laplacian A P (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [laplacian, applyKernel]

end
end RHM
