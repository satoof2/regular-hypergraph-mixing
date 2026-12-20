import RHM.Residual.Spectral
import RHM.Parts.P29S1
import Mathlib.Topology.Sequences

namespace RHM.Residual
open Filter Pairs
open scoped Topology
noncomputable section
variable {r : ℕ}

/-- The only input from ticket 20, specialized to the admissible seat weight. -/
def Concentration (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n → η ≤ s.p →
      expectation s ≤ ε

theorem of_admissible (h : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n → η ≤ s.p →
      0 < Observables.mass (seatPsi (reduced s) (k := s.N / s.r)) →
      Observables.psiEnergy s.N (seatPsi (reduced s) (k := s.N / s.r)) ≤ 2 →
      expectation s ≤ ε) : Concentration r := by
  intro η hη ε hε
  obtain ⟨m,hm⟩ := h η hη ε hε
  exact ⟨m,fun s hr hs hn hp =>
    hm s hr hs hn hp (reduced_weights s hs).1 (reduced_weights s hs).2⟩

theorem finite (s : Parameters) (hs : Feasible s) :
    ratio (reduced s) ≤ 8*expectation s + 8/(s.n:ℝ)^2 := by
  rw [transfer s hs]
  exact linear (reduced s) (reduced_feasible s hs)

lemma tail_zero : Tendsto (fun n : ℕ => 8/(n:ℝ)^2) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h)

theorem ratio_zero (f : AsymptoticFamily r)
    (h : Tendsto (fun i => expectation (f.params i)) atTop (𝓝 0)) :
    Tendsto (fun i => ratio (reduced (f.params i))) atTop (𝓝 0) := by
  have e := (h.const_mul 8).add (tail_zero.comp f.grows)
  rw [mul_zero,zero_add] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun i => ratio_nonneg _ (reduced_feasible _ (f.feasible i))) (fun i => finite _ (f.feasible i))

lemma widen {s : Parameters} {a b : ℝ} (h : result s a) (l : a ≤ b) : result s b := by
  obtain ⟨θ,hp,hg,hv,he,hu⟩ := h
  exact ⟨θ,hp,hg,hv,he.trans l,hu.trans (add_le_add le_rfl l)⟩

theorem interior (h : Concentration r) (η : ℝ) (hη : 0 < η) (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n → η ≤ s.p →
      result s τ := by
  obtain ⟨m,hm⟩ := h η hη (τ^2/16) (by positivity)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (tail_zero.eventually
    (ge_mem_nhds (by positivity : (0:ℝ) < τ^2/2)))
  refine ⟨max m k,fun s hr hs hn hp => widen (spectral s hs) (Real.sqrt_le_iff.mpr ⟨hτ.le,?_⟩)⟩
  exact (finite s hs).trans (by linarith [hm s hr hs (le_of_max_le_left hn) hp,
    show 8/(s.n:ℝ)^2 ≤ τ^2/2 from hk s.n (le_of_max_le_right hn)])

theorem upper (h : Concentration r) (η : ℝ) (hη : 0 < η) (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n → η ≤ s.p →
      s.A / s.N * gap (paperKernel s) ≤ 2*(1-s.p)+τ := by
  obtain ⟨m,hm⟩ := interior h η hη τ hτ
  refine ⟨m,fun s hr hs hn hp => ?_⟩
  obtain ⟨_,_,_,_,_,e⟩ := hm s hr hs hn hp
  exact e

lemma density (s : Parameters) (hs : Feasible s) (hn : 2*s.r ≤ s.n)
    (δ : ℝ) (hd : 0 < δ) (h : δ ≤ (s.q:ℝ)/s.D) : δ/2^(s.r-1) ≤ s.p := by
  have hq := (sizes s hs).2
  have hD : 0 < s.D := hq.trans_le ((min_le_left _ _).trans hs.degree_bound)
  have hn' := (sizes s hs).1
  have l : (s.n:ℝ) ≤ 2 * ((s.n-1+1-(s.r-1):ℕ):ℝ) := by
    exact_mod_cast (show s.n ≤ 2*(s.n-1+1-(s.r-1)) by omega)
  have t := (div_le_iff₀ (by positivity)).mp
    (Nat.pow_le_choose (α := ℝ) (s.r-1) (s.n-1))
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) l (s.r-1)
  rw [mul_pow] at b
  rw [Parameters.p,div_le_div_iff₀ (by positivity) (by positivity)]
  have e := (le_div_iff₀ (by positivity)).mp h
  calc
    _ ≤ δ * (2^(s.r-1) * (s.D * ((s.r-1).factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left t (by positivity))) hd.le
    _ = (δ*s.D) * (((s.r-1).factorial:ℝ)*2^(s.r-1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq (by ring)

theorem interior_density (h : Concentration r) (δ : ℝ) (hd : 0 < δ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = r → Feasible s → n₀ ≤ s.n →
      δ ≤ (s.q:ℝ)/s.D → result s τ := by
  obtain ⟨m,hm⟩ := interior h (δ/2^(r-1)) (by positivity) τ hτ
  refine ⟨max m (2*r),fun s hr hs hn hp => hm s hr hs (le_of_max_le_left hn) ?_⟩
  subst r
  exact density s hs (le_of_max_le_right hn) δ hd hp

end
end RHM.Residual
