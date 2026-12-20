import RHM.Parts.P20S9
import RHM.Parts.P23S5
import RHM.Parts.P26S6

namespace RHM.Parts.P25S7
open Filter P19S1 P12S1 P12S2 Pairs Seats P26S6 P25S2
noncomputable section

variable {m : ℕ} {I : Type} [Fintype I] [Nonempty I]

/-- The finite family from 25-6, evaluated on the smaller degree. -/
def ThirdBound {r : ℕ} (G : I → RHM.Patterns.Case r) : Prop :=
  ∃ n₀ : ℕ, ∀ (s : Parameters), s.r = r → Feasible s → n₀ ≤ s.n →
    ∀ (y : SimpleArr (reduced s).n (reduced s).d (s.N/s.r) (reduced s).r) a b,
    Active s(a,b) y → OrderedPatterns y a b (reduced s).p
      (lift (reduced s) (s.N/s.r) (RHM.Patterns.worst (reduced s) G) y)

/-- Only peak concentration, with the constants used by star_admissible. -/
def Peak (r : ℕ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ (P : ℕ → Parameters) (L : ∀ i, (P19S1.X (P i) → ℝ) → ℝ),
    Tendsto (fun i => (P i).n) atTop atTop → P20S9.Interior r P η →
    (∀ᶠ i in atTop, Admissible (P i) (L i) (4*(r:ℝ)+4) (4*(r:ℝ))) →
    Tendsto (fun i => L i (Correlation.peakB (P i))) atTop (nhds 0)

lemma budget_antitone {i n r : ℕ} (hi : 0 < i) (hin : i ≤ n)
    {η : ℝ} (hη : 0 < η) (d e : ℝ) :
    budget n r η d e ≤ budget i r η d e := by
  have hn : (i:ℝ) ≤ n := by exact_mod_cast hin
  have dec (c : ℝ) (hc : 0 ≤ c) : c/n ≤ c/i :=
    div_le_div_of_nonneg_left hc (by positivity) hn
  have h : P23S3.cost n r 0 η (256*e) ≤ P23S3.cost i r 0 η (256*e) := by
    unfold P23S3.cost
    apply add_le_add_left
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hn (by positivity))
  unfold budget correction
  have hs := dec (2*(r:ℝ)^2) (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (dec _ (by positivity)) _) (by norm_num)) hη.le) hs)
    (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h))
      (Real.sqrt_le_sqrt hs)) (by norm_num))) (by norm_num)

lemma reduced_regime (s : Parameters) (hs : Feasible s) (hn : 3*s.r ≤ s.n)
    (hl : 4 * ((s.r-1:ℕ):ℝ) / Vertex.c s.r ≤ s.n) : Regime (reduced s) := by
  have hf := reduced_feasible s hs
  obtain ⟨x,_,_⟩ := hf.two_states
  refine ⟨reduced_small s,by rw [reduced_q]; exact (sizes s hs).2,
    hf.uniformity,show s.r ≤ s.n by omega,(P30S3.density _ hf).2,
    Parameters.A_pos _ hf x,?_⟩
  rw [mul_comm (Vertex.c _)]
  exact (div_le_iff₀ (Vertex.c_pos hs.uniformity)).mp hl


/-- The threshold is chosen before the law, hence before the function. -/
theorem uniform_budget (G : I → RHM.Patterns.Case (m+1))
    (hr : 2 ≤ m+1) (peak : Peak (m+1)) {η τ : ℝ} (hη : 0 < η) (ht : 0 < τ) :
    ∃ n₀ : ℕ, ∀ s : Parameters, s.r = m+1 → Regime s → n₀ ≤ s.n → η ≤ s.p →
      ∀ L : (P19S1.X s → ℝ) → ℝ, Admissible s L (4*(s.r:ℝ)+4) (4*(s.r:ℝ)) →
      budget s.n (m+1) η (L (RHM.Patterns.worst s G)) (L (P23S5.epsilon s m)) ≤ τ := by
  by_contra! bad
  choose P er reg size den L adm fail using bad
  have hn : Tendsto (fun i => (P i).n) atTop atTop :=
    tendsto_atTop_mono size tendsto_id
  have hu : P20S9.Interior (m+1) P η := Eventually.of_forall fun i =>
    ⟨er i,(reg i).small,(reg i).pos,(reg i).scale,den i,(reg i).density⟩
  have hw : ∀ᶠ i in atTop, Admissible (P i) (L i)
      (4*((m+1:ℕ):ℝ)+4) (4*((m+1:ℕ):ℝ)) := by
    exact Eventually.of_forall fun i => by rw [← er i]; exact adm i
  have hb := peak η hη P L hn hu hw
  have hd := P20S9.union_zero hr hη (by positivity) (by positivity) hn hu hw hb G
  have he := P20S9.union_zero hr hη (by positivity) (by positivity) hn hu hw hb (P23S5.fCases m)
  have lim := budget_tendsto (m+1) η _ _ hd he
  obtain ⟨i,hi,hlt⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds ht))).exists
  exact not_le_of_gt (fail i) ((budget_antitone hi (size i) hη _ _).trans hlt.le)

lemma admissible (s : Parameters) (h : Regime s) {k : ℕ} (g : P19S1.X s → ℝ)
    (hs : 0 < S (k := k) g) (hN : 0 < Squares.N s.n s.d)
    (hj : J (Squares.N s.n s.d) g hN hs ≤ 4*(s.r:ℝ)+4) :
    Admissible s (fun F => E_star g hs (fun z _ => lift s k F z)) (4*s.r+4) (4*s.r) := by
  apply star_admissible s h g hs
  have eq : (s.N:ℝ) = Squares.N s.n s.d := by
    rw [Parameters.N,Nat.cast_mul,Squares.N,h.small]
  unfold J at hj ⊢
  rw [eq]
  exact hj


theorem finite (G : I → RHM.Patterns.Case (m+1)) (s : Parameters)
    (er : s.r = m+1) (h : Regime s) (hn : 3*s.r ≤ s.n)
    {η τ : ℝ} (hη : 0 < η) (hp : η ≤ s.p)
    {k : ℕ} (third : ∀ (y : SimpleArr s.n s.d k s.r) a b, Active s(a,b) y →
      OrderedPatterns y a b s.p (lift s k (RHM.Patterns.worst s G) y))
    (bound : ∀ L : (P19S1.X s → ℝ) → ℝ, Admissible s L (4*(s.r:ℝ)+4) (4*(s.r:ℝ)) →
      budget s.n (m+1) η (L (RHM.Patterns.worst s G)) (L (P23S5.epsilon s m)) ≤ τ)
    (hN : 0 < Squares.N s.n s.d) (g : P19S1.X s → ℝ) (hs : 0 < S (k := k) g)
    (hj : J (Squares.N s.n s.d) g hN hs ≤ 4*(s.r:ℝ)+4) :
    (1-s.p)^2-τ ≤ 2*Z₀ (k := k) g / (Squares.N s.n s.d*S (k := k) g) := by
  have hw := admissible s h g hs hN hj
  have hb := bound _ hw
  have hd := LowerDegrees.Wpos s hw (RHM.Patterns.worst_nonneg s G)
  have hm : 0 < m := by have := h.rank; omega
  have hdens : s.p = (m.factorial:ℝ)*s.d/(s.n:ℝ)^m := by
    rw [Parameters.p,h.small,er,Nat.add_sub_cancel]
  have hq : 0 < s.d := h.small.symm ▸ h.pos
  have hpos := n_pos s h
  rcases s with ⟨n,r,q⟩
  change r = m+1 at er
  subst r
  refine (sub_le_sub_left hb _).trans ?_
  exact (uniformSeat g h.rank hpos hq hn hN hs hη hp h.density hd hdens
    (lift ⟨n,m+1,q⟩ k (RHM.Patterns.worst _ G)) (lift ⟨n,m+1,q⟩ k (P23S5.epsilon _ m))
    (fun y => RHM.Patterns.worst_nonneg _ G (family y.val y.property))
    (fun y => P23S5.epsilon_nonneg _ m (family y.val y.property))
    third (fun y => P23S3.F_of_patterns y (P23S5.f_bound y hm))
    (fun _ => ⟨le_rfl,le_rfl⟩)).2 hj


/-- Pick the permitted error τ itself before quantifying over g. -/
theorem interior (G : I → RHM.Patterns.Case (m+1))
    (third : ThirdBound G) (peak : Peak (m+1)) :
    InteriorControl (m+1) SeatBound := by
  intro η hη τ ht
  by_cases hr : 2 ≤ m+1
  · obtain ⟨n₀,h₀⟩ := third
    obtain ⟨n₁,h₁⟩ := uniform_budget G hr peak hη ht
    obtain ⟨n₂,h₂⟩ := eventually_atTop.1
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (4*((m:ℕ):ℝ) / Vertex.c (m+1))))
    refine ⟨max (max n₀ n₁) (max n₂ (3*(m+1))),?_⟩
    intro s er hs hn hp
    have reg := reduced_regime s hs (by omega) (by
      rw [er,Nat.add_sub_cancel]
      exact h₂ s.n (by omega))
    have den : η ≤ (reduced s).p := by rw [reduced_p]; exact hp
    have hb := h₁ (reduced s) er reg (show n₁ ≤ s.n by omega) den
    refine ⟨τ,ht.le,le_rfl,?_⟩
    exact finite G (reduced s) er reg (show 3*s.r ≤ s.n by omega) hη den
      (h₀ s er hs (by omega)) hb
  · exact ⟨0,fun s er hs => False.elim (hr (er ▸ hs.uniformity))⟩

theorem estimates (G : I → RHM.Patterns.Case (m+1))
    (third : ThirdBound G) (peak : Peak (m+1)) (trace : P26S5.TraceControl (m+1)) :
    Main.Estimates (m+1) :=
  P26S6.estimates_of_interior_trace (interior G third peak) trace

/-- Convert a pointwise estimate on actual configurations to the reduced
parameter interface. The rank and seat count are natural-number identities. -/
theorem third_of_ordered (G : I → RHM.Patterns.Case (m+1)) (n₀ : ℕ)
    (pointwise : ∀ {n d k : ℕ}, n₀ ≤ n → k*(m+1) = n*d →
      ∀ (y : SimpleArr n d k (m+1)) a b, Active s(a,b) y →
        OrderedPatterns y a b (Parameters.p ⟨n,m+1,d⟩)
          (RHM.Patterns.worst ⟨n,m+1,d⟩ G (family y.val y.property))) :
    ThirdBound G := by
  refine ⟨n₀,?_⟩
  rintro ⟨n,r,d⟩ er hs hn
  change r = m+1 at er
  subst r
  exact pointwise hn (reduced_seat_count _ hs)

/-- Rank-polymorphic entry point for the final assembly. -/
theorem interior_control {r : ℕ} (G : I → RHM.Patterns.Case r)
    (third : ThirdBound G) (peak : Peak r) : InteriorControl r SeatBound := by
  cases r with
  | zero =>
    intro _ _ _ _
    refine ⟨0,?_⟩
    intro s er hs
    have := hs.uniformity
    omega
  | succ m => exact interior G third peak

end
end RHM.Parts.P25S7

