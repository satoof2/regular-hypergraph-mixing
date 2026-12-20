import RHM.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Field

/-!
# RHM-30-1: counting `k`-element subfamilies by a binomial coefficient

main.tex (7f61b43) L423 and L425-429: `|Ω| ≤ choose (choose n r) k` and
`log |Ω| ≤ k log (e · choose n r / k)`, used in the mixing-time bound of Theorem 1
(L74-77). Here `k = N / r = n q / r` with `q = min (d, D - d)`.

General finite statements (no chain-specific input):
* `card_le_choose_of_injective` : an injection of `Ω` into the `k`-subsets of a finite set `S`
  gives `card Ω ≤ choose (card S) k`.
* `choose_le_exp_mul_div_pow` : `choose M k ≤ (e M / k)^k` (all `M k`; `k = 0` included).
* `log_le_mul_log_of_card_le_choose` : `0 < card Ω ≤ choose M k ⇒ log card Ω ≤ k log (e M / k)`.

Application to `RHM.State` (only `RHM.Basic` is imported):
* `card_state_le_choose` : `card (State n r d) ≤ choose (choose n r) (N / r)` for feasible
  parameters, where both sides of the complement (`d` and `D - d`) are handled by binomial
  symmetry, not by a complement bijection on states.
* `log_card_state_le` : `log |Ω| ≤ k · log (e · choose n r / k)` with `k = Parameters.k`.
-/

namespace RHM.Parts.P30S1

open Finset

/-! ## General finite statements -/

/-- If `f` maps `Ω` injectively into subsets of `S` of size `k`, then
`card Ω ≤ choose (card S) k`. -/
theorem card_le_choose_of_injective {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (S : Finset α) (k : ℕ) (f : Ω → Finset α) (hf : Function.Injective f)
    (hsub : ∀ x, f x ⊆ S) (hcard : ∀ x, (f x).card = k) :
    Fintype.card Ω ≤ (S.card).choose k := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun x _ => ?_) (fun x _ y _ h => hf h)
  exact Finset.mem_powersetCard.mpr ⟨hsub x, hcard x⟩

/-- The number of `k`-element subsets of a finite type is `choose (card α) k`
(Mathlib's `Finset.card_powersetCard`, restated on `univ`). -/
theorem card_powersetCard_univ (α : Type*) [Fintype α] (k : ℕ) :
    (Finset.powersetCard k (Finset.univ : Finset α)).card = (Fintype.card α).choose k := by
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- `choose M k ≤ (e M / k)^k`. For `k = 0` both sides are `1`. -/
theorem choose_le_exp_mul_div_pow (M k : ℕ) :
    ((M.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * M / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkR k
  -- `k^k / k! ≤ exp k = (exp 1)^k`
  have hexp : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hkR.le k
  calc ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k M
    _ = ((M : ℝ) ^ k / (k : ℝ) ^ k) * ((k : ℝ) ^ k / k.factorial) := by
        field_simp
    _ ≤ ((M : ℝ) ^ k / (k : ℝ) ^ k) * Real.exp 1 ^ k := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity
    _ = (Real.exp 1 * M / k) ^ k := by
        rw [div_pow, mul_pow]
        field_simp
        ring

/-- If `0 < x ≤ choose M k` then `log x ≤ k log (e M / k)`. -/
theorem log_le_mul_log_of_le_choose {x : ℝ} {M k : ℕ} (hx : 0 < x)
    (hle : x ≤ (M.choose k : ℝ)) :
    Real.log x ≤ k * Real.log (Real.exp 1 * M / k) := by
  have h1 : x ≤ (Real.exp 1 * M / k) ^ k := hle.trans (choose_le_exp_mul_div_pow M k)
  calc Real.log x ≤ Real.log ((Real.exp 1 * M / k) ^ k) :=
        Real.log_le_log hx h1
    _ = k * Real.log (Real.exp 1 * M / k) := Real.log_pow (Real.exp 1 * M / k) k

/-- `0 < card Ω ≤ choose M k ⇒ log (card Ω) ≤ k log (e M / k)`. -/
theorem log_le_mul_log_of_card_le_choose {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {M k : ℕ} (hle : Fintype.card Ω ≤ M.choose k) :
    Real.log (Fintype.card Ω) ≤ k * Real.log (Real.exp 1 * M / k) := by
  apply log_le_mul_log_of_le_choose
  · exact_mod_cast Fintype.card_pos
  · exact_mod_cast hle

/-! ## Application to the state space `RHM.State` -/

/-- Incidence double count: every state has `r · |h| = n · d`.
(Same content as RHM-10-1's `RHM.State.r_mul_card`, reproved here so that this module
depends only on `RHM.Basic`.) -/
theorem state_r_mul_card {n r d : ℕ} (h : State n r d) : r * h.val.card = n * d := by
  classical
  have key : ∑ v : Fin n, (h.val.filter (fun e => v ∈ e.val)).card = r * h.val.card := by
    calc ∑ v : Fin n, (h.val.filter (fun e => v ∈ e.val)).card
        = ∑ v : Fin n, ∑ e ∈ h.val, if v ∈ e.val then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ e ∈ h.val, ∑ v : Fin n, if v ∈ e.val then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ h.val, r := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, e.property]
      _ = r * h.val.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← key]
  simp [h.property]

/-- The number of possible edges is `choose n r`. -/
theorem card_edge (n r : ℕ) : Fintype.card (Edge n r) = n.choose r := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- `r · choose n r = n · choose (n-1) (r-1)` for `r ≥ 1` (so `r · |edges| = n · D`). -/
theorem r_mul_choose (n r : ℕ) (hr : 1 ≤ r) :
    r * n.choose r = n * (n - 1).choose (r - 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases n with _ | n'
  · simp
  have := Nat.succ_mul_choose_eq n' r'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at this ⊢
  linarith [this]

/-- The state space injects into the `c`-subsets of all edges for any state size `c`. -/
theorem card_state_le_choose_card {n r d : ℕ} (h₀ : State n r d) (hr : 0 < r) :
    Fintype.card (State n r d) ≤ (n.choose r).choose h₀.val.card := by
  classical
  rw [← card_edge]
  have hsame : ∀ x : State n r d, x.val.card = h₀.val.card := by
    intro x
    have h1 := state_r_mul_card x
    have h2 := state_r_mul_card h₀
    exact Nat.eq_of_mul_eq_mul_left hr (h1.trans h2.symm)
  have := card_le_choose_of_injective (Finset.univ : Finset (Edge n r)) h₀.val.card
    (fun x : State n r d => x.val) Subtype.val_injective (fun x => Finset.subset_univ _) hsame
  simpa [Finset.card_univ] using this

/-- For feasible parameters, `r ∣ N` and `card Ω ≤ choose (choose n r) (N / r)`. -/
theorem card_state_le_choose (s : Parameters) (hs : Feasible s) :
    s.r ∣ s.N ∧ Fintype.card (State s.n s.r s.d) ≤ (s.n.choose s.r).choose (s.N / s.r) := by
  obtain ⟨h₀, -, -⟩ := hs.two_states
  have hr2 := hs.uniformity
  have hr : 0 < s.r := by omega
  have hdD := hs.degree_bound
  set M := s.n.choose s.r with hM
  set c := h₀.val.card with hc
  have hcM : c ≤ M := by
    rw [hM, ← card_edge]
    exact (Finset.card_le_univ _)
  have hrc : s.r * c = s.n * s.d := state_r_mul_card h₀
  have hrM : s.r * M = s.n * s.D := by
    rw [hM, Parameters.D]; exact r_mul_choose s.n s.r (by omega)
  -- complement count: `r (M - c) = n (D - d)`
  have hrc' : s.r * (M - c) = s.n * (s.D - s.d) := by
    rw [Nat.mul_sub, Nat.mul_sub, hrc, hrM]
  have hbound := card_state_le_choose_card h₀ hr
  rw [← hM, ← hc] at hbound
  rcases le_total s.d (s.D - s.d) with hle | hle
  · have hq : s.q = s.d := by rw [Parameters.q]; exact min_eq_left hle
    have hN : s.N = s.r * c := by rw [Parameters.N, hq, hrc]
    refine ⟨⟨c, hN⟩, ?_⟩
    rw [hN, Nat.mul_div_cancel_left _ hr]
    exact hbound
  · have hq : s.q = s.D - s.d := by rw [Parameters.q]; exact min_eq_right hle
    have hN : s.N = s.r * (M - c) := by rw [Parameters.N, hq, hrc']
    refine ⟨⟨M - c, hN⟩, ?_⟩
    rw [hN, Nat.mul_div_cancel_left _ hr, Nat.choose_symm hcM]
    exact hbound

/-- Main application (main.tex L428): for feasible parameters,
`log |Ω| ≤ k · log (e · choose n r / k)` with `k = N / r` as in `Parameters.k`. -/
theorem log_card_state_le (s : Parameters) (hs : Feasible s) :
    Real.log (Fintype.card (State s.n s.r s.d)) ≤
      s.k * Real.log (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k) := by
  obtain ⟨hdvd, hle⟩ := card_state_le_choose s hs
  obtain ⟨h₀, -, -⟩ := hs.two_states
  haveI : Nonempty (State s.n s.r s.d) := ⟨h₀⟩
  have hr : (s.r : ℝ) ≠ 0 := by have := hs.uniformity; positivity
  have hk : s.k = ((s.N / s.r : ℕ) : ℝ) := by
    rw [Parameters.k, Nat.cast_div hdvd hr]
  rw [hk]
  exact log_le_mul_log_of_card_le_choose hle

/-- Product form of the same bound: `card Ω ≤ (e · choose n r / k)^(N / r)`. -/
theorem card_state_le_pow (s : Parameters) (hs : Feasible s) :
    (Fintype.card (State s.n s.r s.d) : ℝ) ≤
      (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k) ^ (s.N / s.r) := by
  obtain ⟨hdvd, hle⟩ := card_state_le_choose s hs
  have hr : (s.r : ℝ) ≠ 0 := by have := hs.uniformity; positivity
  have hk : s.k = ((s.N / s.r : ℕ) : ℝ) := by
    rw [Parameters.k, Nat.cast_div hdvd hr]
  rw [hk]
  exact (Nat.cast_le.mpr hle).trans (choose_le_exp_mul_div_pow _ _)

end RHM.Parts.P30S1
