import RHM.Correlation.Limit
import RHM.Parts.P20S9

namespace RHM.Parts.P20S10
open Filter P19S1 P20S4 P20S2 LowerDegrees Correlation
noncomputable section

/-- Only the numerical remainder is composed with N. Neither the states
nor the laws need to exist at vertex counts skipped by the sequence. -/
lemma transfer {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (r : ℕ) (hr : 2 ≤ r) (Y E : ℕ → ℝ) (M : ℕ → ℕ)
    (b K C a V D c t : ℝ) (hb : 0 < b) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hv : 0 ≤ V) (hd : 0 ≤ D) (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ (M n : ℝ) ≤ c*(n:ℝ)^t)
    (he : Tendsto E atTop (nhds 0))
    (h : ∀ᶠ i in atTop, 0 ≤ Y i ∧ b * Y i ≤ E i + K / Real.sqrt (N i) +
      C*(Real.log (M (N i))/Real.sqrt (N i)) +
      Drift.cost (Real.sqrt (N i)) (a*stepSize (N i) r) V D) :
    Tendsto Y atTop (nhds 0) := by
  let B := fun n : ℕ => K / Real.sqrt n + C*(Real.log (M n)/Real.sqrt n) +
    Drift.cost (Real.sqrt n) (a*stepSize n r) V D
  have lim : Tendsto B atTop (nhds 0) := by
    refine transfer_limit r hr B (fun _ => 0) M 1 K C a V D c t one_pos ha hv hc
      hM tendsto_const_nhds ?_
    filter_upwards [hM] with n u
    have hl := Real.log_nonneg (show (1:ℝ) ≤ M n by exact_mod_cast u.1)
    simp only [B,one_mul,zero_add,le_refl,and_true]
    unfold Drift.cost stepSize
    positivity
  have z := (he.add (lim.comp hn)).div_const b
  rw [zero_add,zero_div] at z
  refine squeeze_zero' (h.mono fun _ u => u.1) ?_ z
  filter_upwards [h] with i u
  rw [le_div_iff₀ hb,mul_comm]
  simpa only [Function.comp_apply,B,add_assoc] using u.2

set_option maxHeartbeats 1600000 in
/-- Weighted peak concentration for arbitrary diverging vertex counts.
The argument order is the expanded interface of P30S6.WeightedPeak. -/
theorem weightedPeak (r : ℕ) (hr : 2 ≤ r) (η K D : ℝ) (hη : 0 < η)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (P : ℕ → Parameters)
    (W : ∀ i, (P19S1.X (P i) → ℝ) → ℝ)
    (hn : Tendsto (fun i => (P i).n) atTop atTop)
    (hu : P20S9.Interior r P η)
    (hw : ∀ᶠ i in atTop, Admissible (P i) (W i) K D) :
    Tendsto (fun i => W i (peakB (P i))) atTop (nhds 0) := by
  have div0 (x : ℝ) : Tendsto (fun i => x / ((P i).n:ℝ)) atTop (nhds 0) :=
    (small_div x).comp hn
  let U := fun n => W n (R (P n) (r-1))
  let V := fun n => W n (globalV (P n).p)
  let T := fun n => W n (rowPeak (P n))
  have hU : Tendsto U atTop (nhds 0) :=
    P20S9.lower_zero hr hη hK hD hn hu hw (r-1) (by omega) le_rfl
  have hc := Vertex.c_pos hr
  have big (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ ((P n).n:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop b)
  have ok : ∀ᶠ n in atTop, (P n).r = r ∧ Regime (P n) ∧
      η ≤ (P n).p ∧ 8*((r-1).factorial:ℝ) ≤ Vertex.c r*η*(P n).n ∧
      Admissible (P n) (W n) K D ∧ 2 ≤ (P n).n := by
    filter_upwards [hu,hw,hn.eventually (eventually_ge_atTop r),big (4*((r-1:ℕ):ℝ)/Vertex.c r),
      big (8*((r-1).factorial:ℝ)/(Vertex.c r * η))] with n u v hn h1 h2
    obtain ⟨er,hd,hq,hA,hp,hp1⟩ := u
    refine ⟨er,⟨hd,hq,by omega,by omega,hp1,hA,?_⟩,hp,?_,v,by omega⟩
    · rw [er,mul_comm (Vertex.c r)]
      exact (div_le_iff₀ hc).mp h1
    · rw [mul_comm (Vertex.c r*η)]
      exact (div_le_iff₀ (by positivity)).mp h2
  have he : Tendsto (fun n => entryError (P n)) atTop (nhds 0) := by
    apply (div0 ((r:ℝ)*r+r+2*cost r+2*penalty r)).congr'
    filter_upwards [ok] with n h
    simp only [entryError,h.1]
  have hs : Tendsto (fun n => squareError (P n)) atTop (nhds 0) := by
    have st : Tendsto (fun n => stepSize (P n).n r) atTop (nhds 0) :=
      squeeze_zero' (Eventually.of_forall fun n => by unfold stepSize; positivity)
        ((hn.eventually (eventually_ge_atTop 1)).mono fun _ h => step_small hr h) (div0 _)
    have t := ((he.add (div0 (2*r+2))).const_mul 2).add (st.mul_const (4*(r:ℝ)))
    simp only [add_zero,mul_zero,zero_mul] at t
    apply t.congr'
    filter_upwards [ok] with n h
    simp only [squareError,squareCost,h.1]
  have hV : Tendsto V atTop (nhds 0) := by
    have t := (hU.const_mul (8*LowerDegrees.gap r)).add
      ((((div0 (((r-1).choose 2:ℕ):ℝ)).pow 2).const_mul (8*LowerDegrees.gap r)).add hs)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at t
    refine transfer hn r hr V _ (fun _ => 1) (4*LowerDegrees.gap r) K 0 2 (8*r) D 1 0
      (by have := gap_pos hr; positivity) hK le_rfl (by norm_num) (by positivity) hD
      one_pos (by simp) t ?_
    filter_upwards [ok] with n u
    obtain ⟨er,g,hp,hsize,v,hn⟩ := u
    letI : NeZero (P n).n := ⟨by omega⟩
    have h := global_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
      (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < (P n).n)) (by rw [er]; exact hsize)
    have a := global_average _ v g
    simp only [er] at h
    simp only [er] at a
    refine ⟨Wpos _ v (by intro x; unfold globalV sqMean mean; positivity),?_⟩
    simp only [zero_mul,add_zero]
    exact h.trans (add_le_add (add_le_add a le_rfl) le_rfl)
  have hH : Tendsto (fun n => Hbudget (P n) η (V n) (U n)) atTop (nhds 0) := by
    have t := ((((sqrt_zero_limit hV).div_const η).add
      (div0 (((r-1).factorial:ℝ)/η))).add
      (hU.add (div0 ((((r-1).choose 2+(r-1):ℕ):ℝ))))).const_mul (↑(r-1):ℝ)
    simp only [zero_div,zero_add,mul_zero] at t
    apply t.congr'
    filter_upwards [ok] with n h
    simp only [Hbudget,h.1]
  have hT : Tendsto T atTop (nhds 0) := by
    have t := (hs.add (hH.const_mul 4)).add ((sqrt_zero_limit hV).const_mul 2)
    simp only [mul_zero,add_zero] at t
    refine transfer hn r hr T _ id (Vertex.c r) K (max (Vertex.c r) 0) 2
      (8*r) D 1 1 hc hK (le_max_right _ _) (by norm_num) (by positivity) hD one_pos ?_ t ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hn]
    filter_upwards [ok] with n u
    obtain ⟨er,g,hp,_,v,hn⟩ := u
    letI : NeZero (P n).n := ⟨by omega⟩
    have h := row_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
      (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < (P n).n)) (by linarith [g.large])
    have a := row_average _ v hη
    simp only [er] at h
    simp only [er] at a
    unfold T rowPeak
    simp only [dif_pos (n_pos _ g)]
    refine ⟨Wpos _ v ?_,h.trans (add_le_add (add_le_add (add_le_add a le_rfl) le_rfl) le_rfl)⟩
    intro x
    refine le_trans ?_ (Finset.le_sup' (fun i => rowV (P n).p i x) (Finset.mem_univ (0 : Fin (P n).n)))
    unfold rowV mean
    positivity
  have t := (he.add (hH.const_mul 2)).add ((sqrt_zero_limit hT).const_mul 2)
  simp only [mul_zero,add_zero] at t
  refine transfer hn r hr _ _ (fun n => Fintype.card (SignedPair n)) 1 K
    (max (2+2*((r-1:ℕ):ℝ)) 0) 1 (4*r) D 2 2 one_pos hK (le_max_right _ _) zero_le_one
    (by positivity) hD (by norm_num) ((eventually_ge_atTop 2).mono signed_card) t ?_
  filter_upwards [ok] with n u
  obtain ⟨er,g,hp,_,v,hn⟩ := u
  letI : NeZero (P n).n := ⟨by omega⟩
  letI : Nonempty (SignedPair (P n).n) :=
    Fintype.card_pos_iff.mp (signed_card _ (by omega : 2 ≤ (P n).n)).1
  have h := signed_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
    (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < (P n).n))
  have a := signed_average _ v hη
  simp only [er] at h
  simp only [er] at a
  refine ⟨Wpos _ v (peakB_nonneg _),?_⟩
  unfold T rowPeak
  simp only [one_mul,dif_pos (n_pos _ g)]
  exact h.trans (add_le_add (add_le_add (add_le_add a le_rfl) le_rfl) le_rfl)

end
end RHM.Parts.P20S10
