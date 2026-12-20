import RHM.Parts.P30S1
import RHM.Spectrum
import Mathlib.Topology.Sequences

/-! Subsequence uniformity and the mixing-time estimate in Theorem 1. -/

namespace RHM.Parts.P30S2

open Filter Spectrum
open scoped Topology

/-- Turn sparse-sequence and fixed interior bounds for the normalized gap into
one threshold valid for all feasible degrees. -/
theorem gap_uniform_of_sparse_interior (r : ℕ) (G : Parameters → ℝ)
    (hp : ∀ s : Parameters, s.r = r → Feasible s → s.p ∈ Set.Icc (0 : ℝ) (1 / 2))
    (sparse : ∀ f : AsymptoticFamily r,
      Tendsto (fun i => (f.params i).p) atTop (𝓝 0) →
      ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
        (1 - (f.params i).p)^3 - τ ≤ G (f.params i) ∧
        G (f.params i) ≤ 2 * (1 - (f.params i).p) + τ)
    (interior : ∀ η : ℝ, 0 < η → ∀ τ : ℝ, 0 < τ →
      ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n → η ≤ s.p →
        (1 - s.p)^3 - τ ≤ G s ∧ G s ≤ 2 * (1 - s.p) + τ)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n →
      (1 - s.p)^3 - τ ≤ G s ∧ G s ≤ 2 * (1 - s.p) + τ := by
  classical
  by_contra failure
  push_neg at failure
  choose s hr hs hn hbad using failure
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun i => (s i).p) (fun i => hp _ (hr i) (hs i))
  have hgrows : Tendsto (fun i => (s (φ i)).n) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  by_cases hzero : p₀ = 0
  · let f : AsymptoticFamily r :=
      ⟨s ∘ φ, fun i => hr (φ i), fun i => hs (φ i), hgrows⟩
    have hgood := sparse f (hzero ▸ hlim) τ hτ
    obtain ⟨i, hl, hu⟩ := hgood.exists
    exact not_lt_of_ge hu (hbad (φ i) hl)
  · have hpos : 0 < p₀ := lt_of_le_of_ne hp₀.1 (Ne.symm hzero)
    obtain ⟨n₀, hb⟩ := interior (p₀ / 2) (by positivity) τ hτ
    have hp' : ∀ᶠ i in atTop, p₀ / 2 < (s (φ i)).p :=
      hlim.eventually (lt_mem_nhds (show p₀ / 2 < p₀ by linarith))
    obtain ⟨i, hi, hpi⟩ := ((hgrows.eventually_ge_atTop n₀).and hp').exists
    obtain ⟨hl, hu⟩ := hb _ (hr (φ i)) (hs (φ i)) hi hpi.le
    exact not_lt_of_ge hu (hbad (φ i) hl)

/-- The ceiling of the logarithmic sufficient time bounds TV at every start. -/
theorem tv_le_at_log_ceiling {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    {P : Kernel Ω} (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) (hg : 0 < gap P) {ε : ℝ} (hε : 0 < ε)
    (x : Ω) :
    tv (kernelPow P ⌈(Real.log (Fintype.card Ω) / 2 + Real.log (1 / ε)) / gap P⌉₊ x)
      uniform ≤ ε := by
  let M : ℝ := Fintype.card Ω
  let L := Real.log M / 2 + Real.log (1 / ε)
  let t := ⌈L / gap P⌉₊
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast Fintype.card_pos (α := Ω)
  have ht : L ≤ (t : ℝ) * gap P := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have hsqrt : Real.sqrt M = Real.exp (Real.log M / 2) := by
    have hsq : Real.exp (Real.log M / 2) ^ 2 = M := by
      rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log hMpos]
    exact (congrArg Real.sqrt hsq).symm.trans (Real.sqrt_sq (Real.exp_nonneg _))
  calc
    tv (kernelPow P t x) uniform ≤ Real.sqrt M * Real.exp (-(t * gap P)) / 2 :=
      tv_le hM hS hL x t
    _ ≤ Real.sqrt M * Real.exp (-L) / 2 := by
      gcongr
    _ = ε / 2 := by
      rw [hsqrt, ← Real.exp_add, show Real.log M / 2 + -L = -Real.log (1 / ε) by
        dsimp [L]
        ring, Real.exp_neg, Real.exp_log (by positivity)]
      rw [one_div, inv_inv]
    _ ≤ ε := by linarith

/-- The original proposal clock is large enough to absorb one rounded step. -/
theorem two_le_proposal_scale (s : Parameters) (hs : Feasible s)
    (hN : 0 < s.N) (hm : 2 ≤ s.m) : 2 ≤ s.A / (s.N : ℝ) := by
  have hr : (2 : ℝ) ≤ s.r := by exact_mod_cast hs.uniformity
  have hNr : (0 : ℝ) < s.N := by exact_mod_cast hN
  have hcount : (s.r : ℝ) * s.m = (s.n : ℝ) * s.d := by
    have hr0 : (s.r : ℝ) ≠ 0 := by linarith
    rw [Parameters.m, mul_comm (s.r : ℝ), div_mul_cancel₀ _ hr0]
  have hq : s.q ≤ s.d := min_le_left _ _
  have hbound : (s.N : ℝ) ≤ (s.r : ℝ) * s.m := by
    rw [hcount, Parameters.N, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity)
  apply (le_div_iff₀ hNr).mpr
  calc
    2 * (s.N : ℝ) ≤ 2 * ((s.r : ℝ) * s.m) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ ((s.r : ℝ) * (s.m - 1)) * ((s.r : ℝ) * s.m) := by
      have hone : 1 ≤ s.m - 1 := by linarith
      have hfactor : (2 : ℝ) ≤ (s.r : ℝ) * (s.m - 1) := by
        simpa using mul_le_mul hr hone (by norm_num) (by linarith : 0 ≤ (s.r : ℝ))
      exact mul_le_mul_of_nonneg_right hfactor (mul_nonneg (by linarith) (by linarith))
    _ = s.A := by rw [Parameters.A]; ring

/-- With a fixed lower bound on the normalized gap, the manuscript's bound
holds simultaneously for every allowed accuracy. The time comparison permits
using a separately defined mixing time for the concrete chain. -/
theorem mixing_le_of_gap_lower (s : Parameters) (hs : Feasible s)
    {P : Kernel (State s.n s.r s.d)} (hM : IsMarkov P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x)
    {c : ℝ} (hc : 0 < c) (hgap : c ≤ (s.A / (s.N : ℝ)) * gap P)
    (hscale : 2 ≤ s.A / (s.N : ℝ)) (mixTime : ℝ → ℕ)
    (htime : ∀ ε t, (∀ x, tv (kernelPow P t x) uniform ≤ ε) → mixTime ε ≤ t) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (mixTime ε : ℝ) ≤ (1 / c + 1) * (s.A / (s.N : ℝ)) *
        (s.k * Real.log (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k) + Real.log (1 / ε)) := by
  intro ε hε hεhalf
  obtain ⟨x, y, hxy⟩ := hs.two_states
  letI : Nontrivial (State s.n s.r s.d) := ⟨x, y, hxy⟩
  let B := s.A / (s.N : ℝ)
  let logCard := Real.log (Fintype.card (State s.n s.r s.d))
  let entropy := s.k * Real.log (Real.exp 1 * (s.n.choose s.r : ℝ) / s.k)
  let F := entropy + Real.log (1 / ε)
  let L := logCard / 2 + Real.log (1 / ε)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) hscale
  have hg : 0 < gap P := by
    by_contra! h
    exact (not_le_of_gt hc) (hgap.trans (mul_nonpos_of_nonneg_of_nonpos hB.le h))
  have hlogCard : 0 ≤ logCard := Real.log_nonneg (by
    exact_mod_cast Fintype.card_pos (α := State s.n s.r s.d))
  have hentropy : logCard ≤ entropy := P30S1.log_card_state_le s hs
  have hlogε : 1 / 2 ≤ Real.log (1 / ε) := by
    have htwo : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hl
    exact hl.trans (Real.log_le_log (by norm_num) htwo)
  have hLnonneg : 0 ≤ L := by dsimp [L]; linarith
  have hLF : L ≤ F := by dsimp [L, F]; linarith
  have hF : 1 / 2 ≤ F := by dsimp [F]; linarith
  have habsorb : 1 ≤ B * F := by
    calc
      (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ B * F := mul_le_mul hscale hF (by norm_num) hB.le
  have hinv : 1 / gap P ≤ B / c := by
    apply (div_le_div_iff₀ hg hc).mpr
    simpa [one_mul] using hgap
  have ht : mixTime ε ≤ ⌈L / gap P⌉₊ :=
    htime ε _ (tv_le_at_log_ceiling hM hS hL hg hε)
  calc
    (mixTime ε : ℝ) ≤ (⌈L / gap P⌉₊ : ℝ) := by exact_mod_cast ht
    _ ≤ L / gap P + 1 := (Nat.ceil_lt_add_one (div_nonneg hLnonneg hg.le)).le
    _ ≤ (B / c) * F + 1 := by
      rw [div_eq_mul_one_div L, mul_comm L]
      exact add_le_add_right (mul_le_mul hinv hLF hLnonneg (by positivity)) 1
    _ ≤ (B / c) * F + B * F := add_le_add_left habsorb _
    _ = (1 / c + 1) * B * F := by ring

end RHM.Parts.P30S2
