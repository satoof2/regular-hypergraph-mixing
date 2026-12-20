import RHM.Parts.P30S3
import RHM.Parts.P30S4

namespace RHM.Main
open Pairs Parts.P30S2 Parts.P30S3 Parts.P30S4 Spectrum Filter
open scoped Topology
noncomputable section
variable {r : ℕ}

/-- Ticket 26 on the smaller state space, with a single error for every f. -/
def Bound (s : Parameters) (τ : ℝ) :=
  Lower (reduced s) (s.N / s.r) ((1-s.p)^3 - τ)

structure Estimates (r : ℕ) : Prop where
  sparse : ∀ f : AsymptoticFamily r, Tendsto (fun i => (f.params i).p) atTop (𝓝 0) →
    ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop, Bound (f.params i) τ
  interior : ∀ η : ℝ, 0 < η → ∀ τ : ℝ, 0 < τ →
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n → η ≤ s.p → Bound s τ

theorem original (s : Parameters) (hs : Feasible s) {τ : ℝ} (h : Bound s τ) :
    (1-s.p)^3 - τ ≤ G s := by
  obtain ⟨x,y,ne⟩ := hs.two_states
  letI : Nontrivial (X s) := ⟨x,y,ne⟩
  have hf := reduced_feasible s hs
  obtain ⟨z,_,_⟩ := hf.two_states
  have hk : s.N / s.r * (reduced s).r = (reduced s).n * (reduced s).d := by
    have e := state_edge_count z (by have := hf.uniformity; omega)
    change z.val.card = s.N / s.r at e
    rw [← e]
    exact state_edge_count_mul z
  obtain ⟨E,hE⟩ := Residual.clock s hs
  refine second_moment_gap (paperKernel_isMarkov s hs) (paperKernel_reversible s)
    (connected s hs) (div_pos (s.A_pos hs x) (N_pos s hs)) ?_
  intro f _
  let g := f ∘ E.symm
  have e : f = g ∘ E := by funext a; simp [g]
  have i (u v : X (reduced s) → ℝ) : inner (u ∘ E) (v ∘ E) = inner u v :=
    Residual.avg_comp E (fun z => u z * v z)
  rw [e,hE,i,i]
  have l := moment (reduced s) hf hk h g
  rw [reduced_N] at l
  exact l

/-- Cap at one so the subsequence argument needs no input from the upper bound. -/
theorem uniform_lower (lo : Estimates r) (τ : ℝ) (ht : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      (1-s.p)^3 - τ ≤ G s := by
  have step (s : Parameters) (hs : Feasible s) (t : ℝ) (h : 0 < t) (b : Bound s t) :
      (1-s.p)^3-t ≤ min (G s) 1 ∧ min (G s) 1 ≤ 2*(1-s.p)+t := by
    obtain ⟨a,d⟩ := density s hs
    have e := pow_le_pow_left₀ (by linarith : 0 ≤ 1-s.p)
      (by linarith : 1-s.p ≤ 1) 3
    exact ⟨le_min (original s hs b) (by linarith),(min_le_right _ _).trans (by linarith)⟩
  obtain ⟨m,hm⟩ := gap_uniform_of_sparse_interior r (fun s => min (G s) 1)
    (fun s _ hs => density s hs)
    (fun f hp t h => (lo.sparse f hp t h).mono fun i b => step _ (f.feasible i) t h b)
    (fun η hη t h => by
      obtain ⟨m,hm⟩ := lo.interior η hη t h
      exact ⟨m,fun s hr hs hn hp => step s hs t h (hm s hr hs hn hp)⟩) τ ht
  exact ⟨m,fun s hr hs hn => (hm s hr hs hn).1.trans (min_le_left _ _)⟩

theorem uniform_upper (hi : Residual.Concentration r) (τ : ℝ) (ht : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      G s ≤ 2*(1-s.p)+τ := by
  obtain ⟨m,hm⟩ := Residual.upper hi (τ/2) (half_pos ht) τ ht
  refine ⟨m,fun s hr hs hn => ?_⟩
  rcases le_total (τ/2) s.p with h|h
  · exact hm s hr hs hn h
  exact (sparse_upper s hs).trans (by linarith)

theorem uniform_gap (lo : Estimates r) (hi : Residual.Concentration r)
    (τ : ℝ) (ht : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      (1-s.p)^3 - τ ≤ G s ∧ G s ≤ 2*(1-s.p)+τ := by
  obtain ⟨i,l⟩ := uniform_lower lo τ ht
  obtain ⟨j,u⟩ := uniform_upper hi τ ht
  exact ⟨max i j,fun s hr hs hn => ⟨l s hr hs (by omega),u s hr hs (by omega)⟩⟩

def OrderBound (s : Parameters) :=
  (1/16:ℝ) * (s.q / ((s.n:ℝ)*s.d^2)) ≤ gap (paperKernel s) ∧
  gap (paperKernel s) ≤ 4 * (s.q / ((s.n:ℝ)*s.d^2))

theorem order (s : Parameters) (hs : Feasible s) (h : (1-s.p)^3-1/16 ≤ G s) :
    OrderBound s := by
  obtain ⟨x,y,ne⟩ := hs.two_states
  letI : Nontrivial (X s) := ⟨x,y,ne⟩
  have hg := gap_pos (paperKernel_isMarkov s hs) (paperKernel_reversible s) (connected s hs)
  obtain ⟨hn,hq⟩ := sizes s hs
  have hd : 0 < s.d := hq.trans_le (min_le_left _ _)
  have hm := m_ge s hs
  have hr : (0:ℝ) < s.r := by exact_mod_cast (by have := hs.uniformity; omega : 0 < s.r)
  have e : (s.n:ℝ)^2*s.d^2 = (s.r:ℝ)^2*s.m^2 := by
    rw [← mul_pow,← mul_pow,Parameters.m,mul_div_cancel₀ _ hr.ne']
  have l : s.A ≤ (s.n:ℝ)^2*s.d^2 := by
    rw [e,Parameters.A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have u : (s.n:ℝ)^2*s.d^2 ≤ 2*s.A := by
    rw [e,Parameters.A,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have a := floor_gap s hs h
  have b := gap_upper s hs
  unfold G at a
  rw [div_mul_eq_mul_div,le_div_iff₀ (N_pos s hs),Parameters.N,Nat.cast_mul] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ (N_pos s hs),Parameters.N,Nat.cast_mul] at b
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < s.n)
    linarith only [a,mul_le_mul_of_nonneg_right l hg.le]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < s.n)
    linarith only [b,mul_le_mul_of_nonneg_right u hg.le]

theorem consequences (lo : Estimates r) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      Mixing s ∧ OrderBound s := by
  obtain ⟨m,hm⟩ := uniform_lower lo (1/16) (by norm_num)
  refine ⟨m,fun s hr hs hn => ?_⟩
  have h := hm s hr hs hn
  exact ⟨mixing s hs h,order s hs h⟩

theorem theorem1 (lo : Estimates r) (hi : Residual.Concentration r)
    (τ δ : ℝ) (ht : 0 < τ) (hd : 0 < δ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      ((1-s.p)^3 - τ ≤ G s ∧ G s ≤ 2*(1-s.p)+τ) ∧
      (δ ≤ (s.q:ℝ)/s.D → Residual.result s τ) ∧ Mixing s ∧ OrderBound s := by
  obtain ⟨i,hi'⟩ := uniform_gap lo hi τ ht
  obtain ⟨j,hj⟩ := Residual.interior_density hi δ hd τ ht
  obtain ⟨k,hk⟩ := consequences lo
  refine ⟨max i (max j k),fun s hr hs hn => ?_⟩
  exact ⟨hi' s hr hs (by omega),hj s hr hs (by omega),hk s hr hs (by omega)⟩

end
end RHM.Main
