import RHM.Observables
import RHM.Vertex
import RHM.Parts.P19S2

namespace RHM.Parts.P19S1
open Finset Codegree P17S2 P18S1 Drift P19S2 P21S2 Filter
noncomputable section

variable (s : Parameters)
abbrev X := State s.n s.r s.d
abbrev Sets (l : ℕ) := ↥(powersetCard l (univ : Finset (Fin s.n)))

lemma positive (x : X s) (l : ℕ) (I : Finset (Fin s.n)) : 0 ≤ C l I x := by
  unfold C Y
  positivity

lemma unit_weight (x : X s) (hd : s.d = s.q) (i j : Fin s.n) : w s x i j ≤ 1 := by
  have h := dist_le s x hd i j
  rw [split_dist] at h
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ corr s x i j by unfold corr; positivity)) h

lemma incoming (x : X s) (hd : s.d = s.q) (hn : 0 < s.n)
    {l : ℕ} (hl : l+1 ≤ s.r) (I : Finset (Fin s.n)) (hI : I.card = l+1)
    (i : Fin s.n) (hi : i ∈ I) :
    (∑ j ∈ univ \ I, w s x i j * C (l+1) (insert j (I.erase i)) x) / s.n ≤
      C l (I.erase i) x := by
  let J := I.erase i
  have hj : J.card = l := by simp [J,card_erase_of_mem hi,hI]
  calc
    _ ≤ (∑ j ∈ univ \ J, C (l+1) (insert j J) x) / s.n := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans (sum_le_sum fun j _ => mul_le_of_le_one_left
        (positive s x _ _) (unit_weight s x hd i j)) ?_
      exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (Subset.refl _) (erase_subset i I))
        (fun j _ _ => positive s x _ _)
    _ = _ := by
      change _ = C l J x
      unfold C Y
      rw [← mul_sum, ← Nat.cast_sum, state_sum_edgeCount_insert, hj,
        show s.r-l = s.r-(l+1)+1 by omega, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
      ring

lemma outgoing (x : X s) (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2)
    (hs : 4 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n)
    (I : Finset (Fin s.n)) (hl : I.card ≤ s.r-1) (i : Fin s.n) :
    Vertex.c s.r / 4 ≤ (∑ j ∈ univ \ I, w s x i j) / s.n := by
  have h := Vertex.row_lower s x hd hq hr hn hp (by linarith) i
  simp only [mean,Fintype.card_fin] at h
  have a : (∑ j ∈ I, w s x i j) ≤ ((s.r-1:ℕ):ℝ) := by
    have t := sum_le_sum (s := I) (fun j _ => unit_weight s x hd i j)
    simp only [sum_const,nsmul_eq_mul,mul_one] at t
    exact t.trans (by exact_mod_cast hl)
  rw [sum_sdiff_eq_sub (subset_univ I),le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

lemma inhabitedSets {l : ℕ} (h : l ≤ s.n) : Nonempty (Sets s l) := by
  obtain ⟨I,hI⟩ := powersetCard_nonempty.mpr
    (show l ≤ (univ : Finset (Fin s.n)).card by simpa)
  exact ⟨⟨I,hI⟩⟩

def values (l : ℕ) (x : X s) (I : Sets s l) := C l I.val x

def M (l : ℕ) (x : X s) :=
  if h : l ≤ s.n then @rootMax _ _ _ (inhabitedSets s h) (values s l) x else 0

lemma attain {l : ℕ} (h : l ≤ s.n) (x : X s) :
    ∃ I, values s l x I = M s l x := by
  letI := inhabitedSets s h
  rw [M,dif_pos h]
  exact rootMax_attains _ _

lemma upper {l : ℕ} (h : l ≤ s.n) (x : X s) (I : Sets s l) :
    values s l x I ≤ M s l x := by
  letI := inhabitedSets s h
  rw [M,dif_pos h]
  exact le_rootMax _ _ _

lemma base (hd : s.d = s.q) (hn : 0 < s.n) (x : X s) : M s 1 x = s.p := by
  obtain ⟨⟨I,hI⟩,e⟩ := attain s hn x
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hI).2
  rw [← e]
  simpa [values] using (C_image x (v := fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _)).trans (codeg_one_eq_p s x hd i)

def b (r l : ℕ) := (l:ℝ) * (Vertex.c r / 4)

theorem sparse_drift (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2) (hA : 0 < s.A)
    (hs : 4 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n)
    {l : ℕ} (hl : l+1 ≤ s.r-1) (hln : l ≤ s.n) (x : X s) (I : Sets s (l+1)) :
    b s.r (l+1) * values s (l+1) x I - ↑(l+1) * M s l x ≤
      scaledLaplacian s.A s.N (paperKernel s) (C (l+1) I.val) x := by
  have hI := (mem_powersetCard.mp I.property).2
  rw [codegree_drift s hA]
  calc
    _ = ∑ _i ∈ I.val, (Vertex.c s.r / 4 * C (l+1) I.val x - M s l x) := by
      rw [sum_const,nsmul_eq_mul,hI]
      unfold b values
      push_cast
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_div,mul_div_right_comm]
      have a := outgoing s x hd hq hr hn hp hs I.val (hI.le.trans hl) i
      have d := incoming s x hd hn (by omega : l+1 ≤ s.r) I.val hI i hi
      have e := upper s hln x ⟨I.val.erase i,mem_powersetCard.mpr
        ⟨subset_univ _,by simp [card_erase_of_mem hi,hI]⟩⟩
      exact sub_le_sub (mul_le_mul_of_nonneg_right a (positive s x _ _)) (d.trans e)

lemma M_nonneg (l : ℕ) (x : X s) : 0 ≤ M s l x := by
  by_cases h : l ≤ s.n
  · obtain ⟨I,e⟩ := attain s h x
    rw [← e]
    exact positive s x _ _
  simp [M,h]

lemma weighted_base (hd : s.d = s.q) (hn : 0 < s.n) (μ v : X s → ℝ)
    (ht : 0 < ∑ x, μ x*v x^2) : wavg μ v (M s 1) = s.p := by
  simp only [wavg,base s hd hn,← sum_mul]
  exact mul_div_cancel_left₀ _ ht.ne'

def Delta (x : X s) :=
  if h : s.r-1 ≤ s.n then @rootMax _ _ _ (inhabitedSets s h)
    (fun z I => Y I.val z) x else 0

lemma last (hr : 2 ≤ s.r) (hn : s.r-1 ≤ s.n) (x : X s) :
    M s (s.r-1) x = Delta s x / s.n := by
  letI := inhabitedSets s hn
  have eq (I : Sets s (s.r-1)) : values s (s.r-1) x I = Y I.val x / s.n := by
    simp [values,C,show s.r-(s.r-1) = 1 by omega,div_eq_mul_inv,mul_comm]
  rw [Delta,dif_pos hn]
  apply le_antisymm
  · obtain ⟨I,e⟩ := attain s hn x
    rw [← e,eq]
    exact div_le_div_of_nonneg_right (le_rootMax (fun z (J : Sets s (s.r-1)) => Y J.val z) x I) (Nat.cast_nonneg _)
  · obtain ⟨I,e⟩ := rootMax_attains (fun z (I : Sets s (s.r-1)) => Y I.val z) x
    rw [← e,← eq]
    exact upper s hn x I

theorem rank_two (hr : s.r = 2) (hd : s.d = s.q) (hn : 0 < s.n) (x : X s) :
    Delta s x / s.n = s.p := by
  rw [← last s (by omega) (by omega),hr,show 2-1 = 1 by decide]
  exact base s hd hn x

theorem sparse_step (hd : s.d = s.q) (hq : 0 < s.q) (hr : 2 ≤ s.r)
    (hn : 0 < s.n) (hp : s.p ≤ 1/2) (hA : 0 < s.A)
    (hs : 4 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n)
    {l : ℕ} (hl : l+1 ≤ s.r-1) (hln : l+1 ≤ s.n)
    (μ v : X s → ℝ) (c t : Kernel (X s)) (α V D K : ℝ) (ha : 0 ≤ α)
    (hm : ∀ x, 0 ≤ μ x) (ht : ∀ x y, 0 ≤ t x y)
    (rev : ∀ x y, μ x*t x y = μ y*t y x) (hc : ∀ x y, t x y ≤ c x y)
    (hg : ∀ f x, gen c f x = scaledLaplacian s.A s.N (paperKernel s) f x)
    (hstep : ∀ x I y, 0 < c x y → |values s (l+1) x I-values s (l+1) y I| ≤ α/s.n)
    (hv : ∀ x I, ∑ y, c x y * |values s (l+1) x I-values s (l+1) y I| ≤ V)
    (hD : ∀ x, v x ≠ 0 → ∑ y, (c x y-t x y) ≤ D)
    (hT : 0 < ∑ x, μ x*v x^2)
    (hK : (∑ x, μ x*v x*gen t v x)/(∑ x, μ x*v x^2) ≤ K) :
    0 ≤ wavg μ v (M s (l+1)) ∧
    b s.r (l+1) * wavg μ v (M s (l+1)) ≤
      ((l+1:ℕ):ℝ) * wavg μ v (M s l) + K / Real.sqrt s.n +
      max (b s.r (l+1)) 0 * (Real.log (s.n.choose (l+1)) / Real.sqrt s.n) +
      cost (Real.sqrt s.n) (α/s.n) V D := by
  letI := inhabitedSets s hln
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => mul_nonneg
      (mul_nonneg (hm x) (sq_nonneg _)) (M_nonneg s _ x)) hT.le
  have H := weighted_maximum_finite μ v (M s (l+1)) (fun x => ((l+1:ℕ):ℝ)*M s l x)
    c t (values s (l+1)) (Real.sqrt s.n) (α/s.n) V D (b s.r (l+1)) (b s.r (l+1))
    (by positivity) (by positivity) hm ht rev hc hstep hv hD (upper s hln) (attain s hln)
    (by
      intro x _ I
      rw [hg]
      convert sparse_drift s hd hq hr hn hp hA hs hl (by omega) x I using 1
      push_cast
      ring) _ rfl hT
  have E : (∑ x, μ x*v x^2*|((l+1:ℕ):ℝ)*M s l x|) =
      ((l+1:ℕ):ℝ)*(∑ x, μ x*v x^2*M s l x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (M_nonneg s l x))]
    ring
  rw [E,mul_div_assoc,show Fintype.card (Sets s (l+1)) = s.n.choose (l+1) by
    simp [Sets,Fintype.card_coe,card_powersetCard]] at H
  exact H.trans (add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _))) le_rfl) le_rfl)

/-- The step hypothesis is the conclusion of sparse_step, with constants allowed
to depend on the level. The induction has no successor case when r = 2. -/
theorem sparse_limit (r : ℕ) (hr : 2 ≤ r) (R : ℕ → ℕ → ℝ)
    (hbase : Tendsto (R 1) atTop (nhds 0))
    (step : ∀ l : ℕ, 1 ≤ l → l+1 ≤ r-1 → ∃ K α V D : ℝ, ∀ᶠ n : ℕ in atTop,
      0 ≤ R (l+1) n ∧ b r (l+1) * R (l+1) n ≤
        ((l+1:ℕ):ℝ) * R l n + K / Real.sqrt n +
        max (b r (l+1)) 0 * (Real.log (n.choose (l+1)) / Real.sqrt n) +
        cost (Real.sqrt n) (α/n) V D) :
    Tendsto (R (r-1)) atTop (nhds 0) := by
  suffices ∀ m : ℕ, m+1 ≤ r-1 → Tendsto (R (m+1)) atTop (nhds 0) by
    simpa only [show r-2+1 = r-1 by omega] using this (r-2) (by omega)
  intro m
  induction m with
  | zero => exact fun _ => hbase
  | succ m ih =>
    intro h
    obtain ⟨K,α,V,D,H⟩ := step (m+1) (by omega) h
    refine weighted_maximum_tendsto _ (fun n => ((m+1+1:ℕ):ℝ) * R (m+1) n)
      (fun n => n.choose (m+1+1)) (b r (m+1+1)) K (max (b r (m+1+1)) 0)
      α V D 1 ((m+1+1:ℕ):ℝ) ?_ one_pos ?_ ?_ H
    · have := Vertex.c_pos hr
      unfold b
      positivity
    · filter_upwards [eventually_ge_atTop (m+1+1)] with n hn
      rw [Real.rpow_natCast,one_mul]
      exact ⟨Nat.choose_pos hn,by exact_mod_cast Nat.choose_le_pow n (m+1+1)⟩
    · simpa only [mul_zero] using (ih (by omega)).const_mul ((m+1+1:ℕ):ℝ)

open P12S1 P12S2 Seats Observables P16S2 Classical

section Changes
variable {n r d k l : ℕ} (I : Finset (Fin n))

def completions (r : ℕ) (I : Finset (Fin n)) : Finset (Edge n r) :=
  univ.filter fun e => I ⊆ e.val

lemma completion_count (hi : I.card = l) :
    (r-l).factorial * (completions r I).card ≤ n^(r-l) := by
  have h : (completions r I).card ≤ n.choose (r-l) := by
    conv_rhs => rw [← Fintype.card_fin n, ← card_univ, ← card_powersetCard]
    refine card_le_card_of_injOn (fun e => e.val \ I) ?_ ?_
    · intro e he
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_sdiff (mem_filter.mp he).2,e.property,hi]⟩
    · intro e he f hf h
      exact Subtype.ext ((sdiff_union_of_subset (mem_filter.mp he).2).symm.trans
        ((congrArg (· ∪ I) h).trans (sdiff_union_of_subset (mem_filter.mp hf).2)))
  exact (Nat.mul_le_mul_left _ h).trans (by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _)

lemma Y_sum (x : State n r d) : Y I x = ∑ e ∈ completions r I, ind e x := by
  unfold Y P17S1.edgeCount P17S1.edgeSets completions ind
  rw [filter_map,card_map,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext e
  simp [and_comm]

variable (z : SimpleArr n d k r)
lemma C_diff (l : ℕ) (t : Sym2 (Seat k r)) :
    |gradient (C l I) t z| ≤
      ((r-l).factorial : ℝ) / (n:ℝ)^(r-l) *
        ∑ e ∈ completions r I, change (family z.1 z.2) (after z t) e := by
  rw [gradient_abs,C,C,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ((r-l).factorial : ℝ) / (n:ℝ)^(r-l)),Y_sum,Y_sum,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← grad_ind,gradient_abs]

theorem code_step (hl : l < r) (hn : 0 < n) (t : Sym2 (Seat k r)) :
    |gradient (C l I) t z| ≤ 4 * ((r-l).factorial:ℝ) / n := by
  by_cases ht : Active t z
  · obtain ⟨p,hp,_⟩ := hasProposal z (dest z t) ⟨t,ht,rfl⟩
    have h := C_diff I z l t
    rw [after,if_pos ht,← hp] at h
    refine h.trans ?_
    have a (B : Edge n r) : (∑ e ∈ completions r I, hit e B) ≤ 1 := by
      simp only [hit,sum_ite_eq']
      split <;> norm_num
    have b := sum_le_sum (s := completions r I) fun e _ => change_bound p e
    simp only [sum_add_distrib] at b
    have u := b.trans (add_le_add (add_le_add (add_le_add (a _) (a _)) (a _)) (a _))
    refine (mul_le_mul_of_nonneg_left u (by positivity :
      0 ≤ ((r-l).factorial:ℝ)/(n:ℝ)^(r-l))).trans ?_
    have hpow : (n:ℝ) ≤ (n:ℝ)^(r-l) :=
      le_self_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n) (by omega)
    rw [div_mul_eq_mul_div,show (1:ℝ)+1+1+1 = 4 by norm_num,mul_comm _ (4:ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  · simp [gradient,grad,ht]; positivity

theorem code_total (hi : I.card = l) (hn : 0 < n) :
    (∑ t, |gradient (C l I) t z|) ≤ 2 * (r:ℝ) * (n * (d:ℝ)) := by
  refine (sum_le_sum fun t _ => C_diff I z l t).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => total_edge z e)
    (by positivity : 0 ≤ ((r-l).factorial:ℝ)/(n:ℝ)^(r-l))).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,div_mul_eq_mul_div]
  apply mul_le_of_le_one_left (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast completion_count (r := r) I hi

end Changes

abbrev ArrS (k : ℕ) := SimpleArr s.n s.d k s.r

def lift (k : ℕ) (F : X s → ℝ) (z : ArrS s k) := F (family z.1 z.2)

structure Regime : Prop where
  small : s.d = s.q
  pos : 0 < s.q
  rank : 2 ≤ s.r
  size : s.r ≤ s.n
  density : s.p ≤ 1/2
  scale : 0 < s.A
  large : 4 * ((s.r-1:ℕ):ℝ) ≤ Vertex.c s.r * s.n

lemma n_pos (h : Regime s) : 0 < s.n := lt_of_lt_of_le (by have := h.rank; omega) h.size
lemma N_pos (h : Regime s) : (0:ℝ) < s.N := by
  exact_mod_cast Nat.mul_pos (n_pos s h) h.pos

theorem code_bounds (h : Regime s) (k : ℕ) {l : ℕ} (hl : l+1 ≤ s.r-1) :
    Bounds (values s (l+1)) (lift s k (M s (l+1)))
      (fun z => ((l+1:ℕ):ℝ) * lift s k (M s l) z) s.N
      (4 * ((s.r-(l+1)).factorial:ℝ) / s.n) (2*s.r) (b s.r (l+1)) (b s.r (l+1)) := by
  have hn := n_pos s h
  have hln : l+1 ≤ s.n := by have := h.size; omega
  constructor
  · exact fun z i => code_step i.val z (by omega : l+1 < s.r) hn
  · intro z i
    rw [div_le_iff₀ (N_pos s h)]
    have t := code_total i.val z (mem_powersetCard.mp i.property).2 hn
    have e : (s.n:ℝ)*s.d = s.N := by simp [Parameters.N,h.small]
    rw [e] at t
    exact t
  · exact fun z => upper s hln _
  · exact fun z => attain s hln _
  · intro z i
    rw [normalized_seat_laplacian s h.scale]
    have a := sparse_drift s h.small h.pos h.rank hn h.density h.scale h.large hl
      (by omega) (family z.1 z.2) i
    unfold lift
    push_cast at *
    unfold values at *
    linarith only [a]

/-- State observables evaluated under a seat law. K and D are uniform budgets. -/
def Admissible (W : (X s → ℝ) → ℝ) (K D : ℝ) : Prop :=
  ∃ (k : ℕ) (H : Type) (_ : Fintype H) (v : ArrS s k → H → ℝ)
    (A : ArrS s k → H → Sym2 (Seat k s.r) → Prop),
    (∀ z h t, A z h t → Active t z) ∧
    (∀ z h t, A z h t → A (act t z) h t) ∧
    (∀ z h, v z h ≠ 0 →
      ((univ.filter fun t => Active t z ∧ ¬ A z h t).card : ℝ) / s.N ≤ D) ∧
    0 < Observables.mass v ∧ Observables.energy s.N A v ≤ K ∧
    ∀ F, W F = law v (lift s k F)

theorem psi_admissible {k : ℕ} {H : Type} [Fintype H] (v : ArrS s k → H → ℝ)
    {K : ℝ} (hm : 0 < Observables.mass v) (he : psiEnergy s.N v ≤ K) :
    Admissible s (fun F => law v (lift s k F)) K 0 := by
  refine ⟨k,H,inferInstance,v,fun z _ t => Active t z,fun _ _ _ h => h,
    fun z _ t h => (isInvolutiveOnActive t z h).1,?_,hm,he,fun _ => rfl⟩
  intros; simp

theorem uniform_admissible (k : ℕ) [Nonempty (ArrS s k)] :
    Admissible s (fun F => mean (lift s k F)) 0 0 := by
  let v := fun (_ : ArrS s k) (_ : Unit) => (1:ℝ)
  have hm : Observables.mass v = 1 := by
    have hc : (Fintype.card (ArrS s k) : ℝ) ≠ 0 := by positivity
    simp [Observables.mass,mean,v,hc]
  have he : psiEnergy s.N v ≤ 0 := by simp [psiEnergy,Observables.energy,L_t,v,mean]
  simpa [law,hm,v] using psi_admissible s v (by rw [hm]; norm_num) he

theorem star_admissible {k : ℕ} (h : Regime s) (f : X s → ℝ)
    (hs : 0 < S (k := k) f) (hj : J s.N f (N_pos s h) hs ≤ 4*(s.r:ℝ)+4) :
    Admissible s (fun F => E_star f hs (fun z _ => lift s k F z)) (4*s.r+4) (4*s.r) := by
  refine ⟨k,Sym2 (Seat k s.r),inferInstance,fun z t => gradient f t z,eligible,
    fun _ _ _ a => a.2.1,eligible_rev,?_,hs,hj,fun _ => rfl⟩
  intro z t ht
  have ha : Active t z := by
    by_contra hn
    exact ht (by simp [gradient,grad,hn])
  have a := deleted_card z t ha
  rw [show s.n*s.d = s.N by rw [h.small]; rfl] at a
  rw [div_le_iff₀ (N_pos s h)]
  exact_mod_cast a

theorem weighted_one {W : (X s → ℝ) → ℝ} {K D : ℝ} (h : Regime s)
    (hw : Admissible s W K D) : W (M s 1) = s.p := by
  obtain ⟨k,H,inst,v,A,_,_,_,hm,_,eq⟩ := hw
  rw [eq,law]
  have e : mean (fun z => ∑ i, v z i ^ 2 * lift s k (M s 1) z) =
      Observables.mass v * s.p := by
    simp only [mean,Observables.mass,lift,base s h.small (n_pos s h),← sum_mul]
    ring
  rw [e,mul_div_cancel_left₀ _ hm.ne']

theorem weighted_step {W : (X s → ℝ) → ℝ} {K D : ℝ} (h : Regime s)
    (hw : Admissible s W K D) {l : ℕ} (hl : l+1 ≤ s.r-1) :
    0 ≤ W (M s (l+1)) ∧
    b s.r (l+1) * W (M s (l+1)) ≤
      ((l+1:ℕ):ℝ) * W (M s l) + K / Real.sqrt s.n +
      max (b s.r (l+1)) 0 * (Real.log (s.n.choose (l+1)) / Real.sqrt s.n) +
      cost (Real.sqrt s.n) (4 * ((s.r-(l+1)).factorial:ℝ) / s.n) (2*s.r) D := by
  obtain ⟨k,H,inst,v,A,sub,rev,loss,hm,he,eq⟩ := hw
  rw [eq,eq]
  constructor
  · unfold law mean
    exact div_nonneg (div_nonneg (sum_nonneg fun z _ => sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (M_nonneg s _ _)) (Nat.cast_nonneg _)) hm.le
  have hn := n_pos s h
  letI := inhabitedSets s (show l+1 ≤ s.n by have := h.size; omega)
  have a := Observables.maximum (code_bounds s h k hl) (N_pos s h)
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < s.n)) (by positivity)
    v A sub rev loss hm he
  have e : law v (fun z => |((l+1:ℕ):ℝ) * lift s k (M s l) z|) =
      ((l+1:ℕ):ℝ) * law v (lift s k (M s l)) := by
    unfold law mean
    rw [← mul_div_assoc,← mul_div_assoc,mul_sum]
    congr 2
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [lift]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (M_nonneg s l _))]
    ring
  rw [e,show Fintype.card (Sets s (l+1)) = s.n.choose (l+1) by
    simp [Sets,Fintype.card_coe,card_powersetCard]] at a
  exact a

/-- The sparse conclusion along any eventually admissible sequence, with
fixed energy and deletion bounds. No drift or variation hypotheses remain. -/
theorem sparse_delta (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (X (P n) → ℝ) → ℝ) (K D : ℝ)
    (hp : Tendsto (fun n => (P n).p) atTop (nhds 0))
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ Regime (P n) ∧
      Admissible (P n) (W n) K D) :
    Tendsto (fun n => W n (fun x => Delta (P n) x / (P n).n)) atTop (nhds 0) := by
  have a : Tendsto (fun n => W n (M (P n) (r-1))) atTop (nhds 0) := by
    refine sparse_limit r hr (fun l n => W n (M (P n) l)) ?_ ?_
    · apply hp.congr'
      filter_upwards [hu] with n u
      exact (weighted_one _ u.2.2.1 u.2.2.2).symm
    · intro l _ hl
      refine ⟨K,4 * ((r-(l+1)).factorial:ℝ),2*r,D,?_⟩
      filter_upwards [hu] with n u
      obtain ⟨en,er,h,hw⟩ := u
      have t := weighted_step (P n) h hw (l := l) (by rw [er]; exact hl)
      rw [er,en] at t
      exact t
  apply a.congr'
  filter_upwards [hu] with n u
  obtain ⟨_,er,h,_⟩ := u
  rw [← er]
  exact congrArg (W n) (funext (last _ h.rank (by have := h.size; omega)))

lemma eventually_regime (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (hp : Tendsto (fun n => (P n).p) atTop (nhds 0))
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A) :
    ∀ᶠ n in atTop, Regime (P n) := by
  have hsize : ∀ᶠ n : ℕ in atTop, 4 * ((r-1:ℕ):ℝ) / Vertex.c r ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hu,hsize,eventually_ge_atTop r,
    hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n u hs hn hd
  obtain ⟨en,er,eq,hq,ha⟩ := u
  refine ⟨eq,hq,by rw [er]; exact hr,by rw [er,en]; exact hn,le_of_lt hd,ha,?_⟩
  rw [er,en,mul_comm (Vertex.c r)]
  exact (div_le_iff₀ (Vertex.c_pos hr)).mp hs

theorem sparse (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (X (P n) → ℝ) → ℝ) (K D : ℝ)
    (hp : Tendsto (fun n => (P n).p) atTop (nhds 0))
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (W n) K D) :
    Tendsto (fun n => W n (fun x => Delta (P n) x / (P n).n)) atTop (nhds 0) := by
  apply sparse_delta r hr P W K D hp
  filter_upwards [hu,eventually_regime r hr P hp hu,hw] with n u h w
  exact ⟨u.1,u.2.1,h,w⟩

end
end RHM.Parts.P19S1
