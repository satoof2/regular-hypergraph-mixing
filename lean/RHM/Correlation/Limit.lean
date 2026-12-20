import RHM.Correlation.Averages
namespace RHM.Correlation
open Filter Parts.P19S1 Parts.P20S4 Parts.P20S2 LowerDegrees
noncomputable section

def rowPeak (s : Parameters) (x : State s.n s.r s.d) :=
  if hn : 0 < s.n then
    letI : NeZero s.n := ⟨hn.ne'⟩
    rowMax s x
  else 0

lemma step_small {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    stepSize n r ≤ 8*((r-1).factorial:ℝ)/n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_self_pow₀ h (by omega : r-1 ≠ 0))

lemma transfer_limit (r : ℕ) (hr : 2 ≤ r) (Y E : ℕ → ℝ) (M : ℕ → ℕ)
    (b K C a V D c t : ℝ) (hb : 0 < b) (ha : 0 ≤ a) (hv : 0 ≤ V) (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 1 ≤ M n ∧ (M n : ℝ) ≤ c*(n:ℝ)^t)
    (he : Tendsto E atTop (nhds 0))
    (h : ∀ᶠ n in atTop, 0 ≤ Y n ∧ b * Y n ≤ E n + K / Real.sqrt n +
      C*(Real.log (M n)/Real.sqrt n) + Drift.cost (Real.sqrt n) (a*stepSize n r) V D) :
    Tendsto Y atTop (nhds 0) := by
  apply Drift.weighted_maximum_tendsto Y E M b K C (a*(8*((r-1).factorial:ℝ)))
    V |D| c t hb hc hM he
  filter_upwards [h,eventually_ge_atTop 1] with n u hn
  refine ⟨u.1,u.2.trans (add_le_add le_rfl ?_)⟩
  have hs := mul_le_mul_of_nonneg_left (step_small hr hn) ha
  rw [← mul_div_assoc] at hs
  have hp : 0 ≤ a*stepSize n r := by unfold stepSize; positivity
  unfold Drift.cost
  refine add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self D) hp).trans
    (mul_le_mul_of_nonneg_right hs (abs_nonneg D))) ?_
  have exp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n))
  gcongr

lemma signed_card (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ Fintype.card (SignedPair n) ∧ (Fintype.card (SignedPair n) : ℝ) ≤ 2*(n:ℝ)^(2:ℝ) := by
  constructor
  · letI : Nonempty (SignedPair n) := ⟨(⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩,true)⟩
    exact Fintype.card_pos
  · have h := Fintype.card_le_of_injective
      (fun t : SignedPair n => (t.1.val,t.2))
      (by rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,d⟩; simp)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    rw [Real.rpow_two,sq,mul_comm 2]
    simp only [SignedPair,Fintype.card_prod,Fintype.card_bool]
    exact_mod_cast h

lemma small_div (c : ℝ) : Tendsto (fun n : ℕ => c / (n:ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma sqrt_zero_limit {f : ℕ → ℝ} (h : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n => Real.sqrt (f n)) atTop (nhds 0) := by
  simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h

set_option maxHeartbeats 1200000 in
theorem xi_interior (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (State (P n).n (P n).r (P n).d → ℝ) → ℝ)
    (K D η : ℝ) (hη : 0 < η)
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A ∧ η ≤ (P n).p ∧ (P n).p ≤ 1/2)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (W n) K D) :
    Tendsto (fun n => W n (Patterns.xi (P n))) atTop (nhds 0) := by
  let U := fun n => W n (R (P n) (r-1))
  let V := fun n => W n (globalV (P n).p)
  let T := fun n => W n (rowPeak (P n))
  have hU : Tendsto U atTop (nhds 0) :=
    interior r hr P W K D η hη hu hw (r-1) (by omega) le_rfl
  have hc := Vertex.c_pos hr
  have big (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)
  have ok : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ Regime (P n) ∧
      η ≤ (P n).p ∧ 8*((r-1).factorial:ℝ) ≤ Vertex.c r*η*n ∧
      Admissible (P n) (W n) K D ∧ 2 ≤ n := by
    filter_upwards [hu,hw,eventually_ge_atTop r,big (4*((r-1:ℕ):ℝ)/Vertex.c r),
      big (8*((r-1).factorial:ℝ)/(Vertex.c r * η))] with n u v hn h1 h2
    obtain ⟨en,er,hd,hq,hA,hp,hp1⟩ := u
    refine ⟨en,er,⟨hd,hq,by omega,by omega,hp1,hA,?_⟩,hp,?_,v,by omega⟩
    · rw [er,en,mul_comm (Vertex.c r)]
      exact (div_le_iff₀ hc).mp h1
    · rw [mul_comm (Vertex.c r*η)]
      exact (div_le_iff₀ (by positivity)).mp h2
  have he : Tendsto (fun n => entryError (P n)) atTop (nhds 0) := by
    apply (small_div ((r:ℝ)*r+r+2*cost r+2*penalty r)).congr'
    filter_upwards [ok] with n h
    simp only [entryError,h.1,h.2.1]
  have hs : Tendsto (fun n => squareError (P n)) atTop (nhds 0) := by
    have st : Tendsto (fun n => stepSize n r) atTop (nhds 0) :=
      squeeze_zero' (Eventually.of_forall fun n => by unfold stepSize; positivity)
        ((eventually_ge_atTop 1).mono fun _ hn => step_small hr hn) (small_div _)
    have t := ((he.add (small_div (2*r+2))).const_mul 2).add (st.mul_const (4*(r:ℝ)))
    simp only [add_zero,mul_zero,zero_mul] at t
    apply t.congr'
    filter_upwards [ok] with n h
    simp only [squareError,squareCost,h.1,h.2.1]
  have hV : Tendsto V atTop (nhds 0) := by
    have t := (hU.const_mul (8*LowerDegrees.gap r)).add
      ((((small_div (((r-1).choose 2:ℕ):ℝ)).pow 2).const_mul (8*LowerDegrees.gap r)).add hs)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at t
    refine transfer_limit r hr V _ (fun _ => 1) (4*LowerDegrees.gap r) K 0 2 (8*r) D 1 0
      (by have := gap_pos hr; positivity) (by norm_num) (by positivity)
      one_pos (by simp) t ?_
    filter_upwards [ok] with n u
    obtain ⟨en,er,g,hp,hsize,v,hn⟩ := u
    letI : NeZero (P n).n := ⟨by omega⟩
    have h := global_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
      (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < n)) (by rw [er,en]; exact hsize)
    have a := global_average _ v g
    simp only [er,en] at h
    simp only [er,en] at a
    refine ⟨Wpos _ v (by intro x; unfold globalV sqMean mean; positivity),?_⟩
    simp only [zero_mul,add_zero]
    exact h.trans (add_le_add (add_le_add a le_rfl) le_rfl)
  have hH : Tendsto (fun n => Hbudget (P n) η (V n) (U n)) atTop (nhds 0) := by
    have t := ((((sqrt_zero_limit hV).div_const η).add
      (small_div (((r-1).factorial:ℝ)/η))).add
      (hU.add (small_div ((((r-1).choose 2+(r-1):ℕ):ℝ))))).const_mul (↑(r-1):ℝ)
    simp only [zero_div,zero_add,mul_zero] at t
    apply t.congr'
    filter_upwards [ok] with n h
    simp only [Hbudget,h.1,h.2.1]
  have hT : Tendsto T atTop (nhds 0) := by
    have t := (hs.add (hH.const_mul 4)).add ((sqrt_zero_limit hV).const_mul 2)
    simp only [mul_zero,add_zero] at t
    refine transfer_limit r hr T _ id (Vertex.c r) K (max (Vertex.c r) 0) 2
      (8*r) D 1 1 hc (by norm_num) (by positivity) one_pos ?_ t ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hn]
    filter_upwards [ok] with n u
    obtain ⟨en,er,g,hp,_,v,hn⟩ := u
    letI : NeZero (P n).n := ⟨by omega⟩
    have h := row_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
      (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < n)) (by linarith [g.large])
    have a := row_average _ v hη
    simp only [er,en] at h
    simp only [er] at a
    unfold T rowPeak
    simp only [dif_pos (n_pos _ g)]
    refine ⟨Wpos _ v ?_,h.trans (add_le_add (add_le_add (add_le_add a le_rfl) le_rfl) le_rfl)⟩
    intro x
    refine le_trans ?_ (Finset.le_sup' (fun i => rowV (P n).p i x) (Finset.mem_univ (0 : Fin (P n).n)))
    unfold rowV mean
    positivity
  apply xi_zero r hr P W K D η hη (hu.mono fun n h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩) hw
  have t := (he.add (hH.const_mul 2)).add ((sqrt_zero_limit hT).const_mul 2)
  simp only [mul_zero,add_zero] at t
  refine transfer_limit r hr _ _ (fun n => Fintype.card (SignedPair n)) 1 K
    (max (2+2*((r-1:ℕ):ℝ)) 0) 1 (4*r) D 2 2 one_pos zero_le_one
    (by positivity) (by norm_num) ((eventually_ge_atTop 2).mono signed_card) t ?_
  filter_upwards [ok] with n u
  obtain ⟨en,er,g,hp,_,v,hn⟩ := u
  letI : NeZero (P n).n := ⟨by omega⟩
  letI : Nonempty (SignedPair (P n).n) :=
    Fintype.card_pos_iff.mp (signed_card _ (by omega : 2 ≤ (P n).n)).1
  have h := signed_weighted _ v g.small g.pos g.rank g.density g.scale hη hp
    (Real.sqrt_pos_of_pos (by positivity : (0:ℝ) < n))
  have a := signed_average _ v hη
  simp only [er,en] at h
  simp only [er] at a
  refine ⟨Wpos _ v (peakB_nonneg _),?_⟩
  unfold T rowPeak
  simp only [one_mul,dif_pos (n_pos _ g)]
  exact h.trans (add_le_add (add_le_add (add_le_add a le_rfl) le_rfl) le_rfl)

end
end RHM.Correlation
