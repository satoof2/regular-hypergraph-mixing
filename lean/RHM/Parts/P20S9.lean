import RHM.Correlation.Weight

namespace RHM.Parts.P20S9
open Filter Finset P19S1 P19S2 P20S2 P18S2 P12S1 P12S2 LowerDegrees Patterns Codegree
noncomputable section

/-- Compose only the numerical remainder with the vertex counts. -/
private theorem step {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (a : ℕ) (b K α V D e : ℝ) (hb : 0 < b) (hk : 0 ≤ K)
    (ha : 0 ≤ α) (hv : 0 ≤ V) (hd : 0 ≤ D)
    {Y B : ℕ → ℝ} (ht : Tendsto B atTop (nhds 0))
    (h : ∀ᶠ i in atTop, 0 ≤ Y i ∧ b * Y i ≤
      B i + e / N i + K / Real.sqrt (N i) +
      b * (Real.log ((N i)^a : ℕ) / Real.sqrt (N i)) +
      Drift.cost (Real.sqrt (N i)) (α/N i) V D) :
    Tendsto Y atTop (nhds 0) := by
  let E := fun n : ℕ => K / Real.sqrt n +
    b * (Real.log (n^a : ℕ) / Real.sqrt n) + Drift.cost (Real.sqrt n) (α/n) V D
  have z : Tendsto E atTop (nhds 0) := by
    apply Drift.weighted_maximum_tendsto E (fun _ => 0) (fun n => n^a)
      1 K b α V D 1 a one_pos one_pos _ tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn'
      have hl := Real.log_nonneg (show (1:ℝ) ≤ ↑(n^a) by exact_mod_cast one_le_pow₀ hn')
      simp only [one_mul, zero_add, E, le_refl, and_true]
      unfold Drift.cost
      positivity
    filter_upwards [eventually_ge_atTop 1] with n u
    rw [Real.rpow_natCast, one_mul, Nat.cast_pow]
    exact ⟨one_le_pow₀ u, le_rfl⟩
  have t : Tendsto (fun i => e / (N i:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have lim := (((ht.add t).add (z.comp hn)).div_const b)
  rw [add_zero, add_zero, zero_div] at lim
  refine squeeze_zero' (h.mono fun _ u => u.1) ?_ lim
  filter_upwards [h] with i u
  rw [le_div_iff₀ hb, mul_comm]
  simpa only [Function.comp_apply, E, add_assoc] using u.2

def Interior (r : ℕ) (P : ℕ → Parameters) (η : ℝ) : Prop :=
  ∀ᶠ i in atTop, (P i).r = r ∧ (P i).d = (P i).q ∧
    0 < (P i).q ∧ 0 < (P i).A ∧ η ≤ (P i).p ∧ (P i).p ≤ 1/2

variable {r : ℕ} {P : ℕ → Parameters} {L : ∀ i, (X (P i) → ℝ) → ℝ}
  {K D η : ℝ} (hr : 2 ≤ r) (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D)
  (hn : Tendsto (fun i => (P i).n) atTop atTop) (hu : Interior r P η)
  (hw : ∀ᶠ i in atTop, Admissible (P i) (L i) K D)
  (hB : Tendsto (fun i => L i (Correlation.peakB (P i))) atTop (nhds 0))

include hr hη hn hu hw hB in
theorem xi_zero : Tendsto (fun i => L i (xi (P i))) atTop (nhds 0) := by
  have t : Tendsto (fun i => ((r-1).factorial:ℝ)/η/(P i).n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  apply Correlation.weight_zero (1/η) hB t
  filter_upwards [hu, hw, hn.eventually (eventually_gt_atTop 0)] with i u v np
  obtain ⟨er,hd,hq,_,hp,_⟩ := u
  have b := Correlation.weighted_xi_le _ v np hd hq hη hp
  have c := Correlation.collision_ratio_le _ (by rw [er]; exact hr) np hq hη hp
  rw [er] at b c
  refine ⟨Wpos _ v (xi_nonneg _), ?_⟩
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using b.trans (add_le_add_left c _)

include hr hη hK hD hn hu hw in
theorem lower_zero : ∀ l, 1 ≤ l → l ≤ r-1 →
    Tendsto (fun i => L i (R (P i) l)) atTop (nhds 0) := by
  have hc := Vertex.c_pos hr
  have big (b : ℝ) : ∀ᶠ i in atTop, b ≤ ((P i).n:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop b)
  have ok : ∀ᶠ i in atTop, (P i).r = r ∧ Regime (P i) ∧
      (∀ x : X (P i), RelayCondition (w (P i) x)
        (Vertex.c (P i).r / 8) (Vertex.c (P i).r / 2)) ∧ Admissible (P i) (L i) K D := by
    filter_upwards [hu,hw,hn.eventually (eventually_ge_atTop r),
      big (4*((r-1:ℕ):ℝ)/Vertex.c r), big (8*((r-1).factorial:ℝ)/(Vertex.c r * η))]
      with i u v n h1 h2
    obtain ⟨er,hd,hq,hA,hp,hp1⟩ := u
    have h : Regime (P i) := by
      refine ⟨hd,hq,by rw [er]; exact hr,by rw [er]; exact n,hp1,hA,?_⟩
      rw [er,mul_comm (Vertex.c r)]
      exact (div_le_iff₀ hc).mp h1
    refine ⟨er,h,interior_regime _ h hp ?_,v⟩
    rw [er,mul_comm (Vertex.c r * η)]
    exact (div_le_iff₀ (by positivity)).mp h2
  intro l
  induction l with
  | zero => intro h; omega
  | succ l ih =>
    intro _ top
    by_cases h : l = 0
    · subst l
      exact tendsto_const_nhds.congr' (ok.mono fun i u => (first _ u.2.2.2 u.2.1.small).symm)
    have hg := gap_pos hr
    have base := (ih (by omega) (by omega)).const_mul (slope r (l+1))
    rw [mul_zero] at base
    have moments (a : ℕ) (ha : a ≤ l+1) :
        Tendsto (fun i => L i (peak (P i) (l+1) a)) atTop (nhds 0) := by
      induction a with
      | zero =>
        apply step hn 0 (slope r (l+1)) K (2*alpha r (l+1)) (4*r) D (freeErr r l)
          (by unfold LowerDegrees.slope; positivity) hK (by unfold alpha; positivity) (by positivity) hD base
        filter_upwards [ok] with i u
        obtain ⟨er,g,relay,v⟩ := u
        have t := free_step _ g v (l:=l) (by rw [er]; omega) relay
        rw [er] at t
        exact t
      | succ a ia =>
        have z := (ia (by omega)).sqrt.const_mul (2*((a+1:ℕ):ℝ))
        rw [Real.sqrt_zero,mul_zero] at z
        apply step hn (a+1) (rootSlope r (a+1)) K (2*alpha r (l+1)) (4*r) D (err r (l+1))
          (by unfold rootSlope; positivity) hK (by unfold alpha; positivity) (by positivity) hD z
        filter_upwards [ok] with i u
        obtain ⟨er,g,_,v⟩ := u
        have t := rooted_step _ g v (l:=l+1) (by rw [er]; omega) (show a < l+1 by omega)
        rw [er] at t
        exact t
    have last := ok.mono fun i u => terminal _ u.2.2.2 (n_pos _ u.2.1) (l+1)
    exact squeeze_zero' (last.mono fun _ u => u.1) (last.mono fun _ u => u.2)
      (by simpa only [Real.sqrt_zero] using (moments (l+1) le_rfl).sqrt)

include hr hη hK hD hn hu hw hB

theorem edge_zero : Tendsto (fun i => L i (edgeErr (P i))) atTop (nhds 0) := by
  have t : Tendsto (fun i => ((r-1:ℕ):ℝ)/(P i).n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have z := lower_zero hr hη hK hD hn hu hw (r-1) (by omega) le_rfl
  have a := ((xi_zero hr hη hn hu hw hB).add (z.add t)).const_mul (r:ℝ)
  rw [add_zero,add_zero,mul_zero] at a
  apply a.congr'
  filter_upwards [hu,hw] with i u v
  rw [edgeErr_mean _ v,u.1]

/-- The estimate is affine in the mean edge error. Only its constant
term needs the polynomial root bound as a function of vertex count. -/
theorem pattern_zero {h f : ℕ} (G : Pattern r h f) :
    Tendsto (fun i => L i (error (P i) G)) atTop (nhds 0) := by
  let m := G.edges.card
  let E := fun i => P21S2.estimate (P i).n r m (Fintype.card (Patterns.Roots (P i).n h))
    (Real.sqrt (P i).n) K D (L i (edgeErr (P i)))
  have base := P21S2.estimate_zero r m K D (fun n => Fintype.card (Patterns.Roots n h))
    (fun _ => 0) 1 h one_pos hK hD (roots_poly h)
    (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds
  have lim : Tendsto E atTop (nhds 0) := by
    have z := ((edge_zero hr hη hK hD hn hu hw hB).const_mul (m:ℝ)).add (base.comp hn)
    rw [mul_zero,zero_add] at z
    apply z.congr
    intro i
    simp only [E, Function.comp_apply, P21S2.estimate, P21S2.loss, mul_zero, zero_add, add_assoc]
  refine P21S2.tendsto_of_pattern_bound _ E (fun i => r*(1-(P i).p)) G.factor 1
    (Nat.cast_nonneg _) one_pos ?_ ?_ ?_ lim
  · filter_upwards [hu] with i u
    obtain ⟨_,_,_,_,_,hp⟩ := u
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  · filter_upwards [hu, hw, hn.eventually (eventually_ge_atTop r),
      hn.eventually (eventually_ge_atTop (2*h)), hn.eventually (eventually_ge_atTop (h+f))]
      with i u v n large room
    obtain ⟨er,hd,hq,hA,_,hp⟩ := u
    have g : Ready (P i) := ⟨hd,hq,by rw [er]; exact hr,by rw [er]; exact n,hA,hp⟩
    have a := pattern_bound _ G er.symm large room g v hK hD
    unfold allowance at a
    rw [er, ← mul_div_assoc] at a
    exact ⟨Wpos _ v (error_nonneg _ _),a⟩
  filter_upwards [hw, hn.eventually (roots_poly h)] with i v u
  have he := Wpos _ v (edgeErr_nonneg _)
  have hl : 0 ≤ Real.log (2*(Fintype.card (Patterns.Roots (P i).n h):ℝ)) :=
    Real.log_nonneg (by
      have : (1:ℝ) ≤ Fintype.card (Patterns.Roots (P i).n h) := by exact_mod_cast u.1
      linarith)
  unfold E P21S2.estimate P21S2.loss P21S2.pairCost Drift.cost
  positivity

theorem union_zero {I : Type} [Fintype I] [Nonempty I] (G : I → Case r) :
    Tendsto (fun i => L i (worst (P i) G)) atTop (nhds 0) := by
  have t := tendsto_finset_sum (univ : Finset I) (fun j _ =>
    pattern_zero hr hη hK hD hn hu hw hB (G j).pattern)
  simp only [sum_const_zero] at t
  exact squeeze_zero' (hw.mono fun _ v => Wpos _ v (worst_nonneg _ G))
    (hw.mono fun _ v => union_le _ G v) t

end
end RHM.Parts.P20S9
