import RHM.Orbit
import RHM.Parts.P23S1.Sparse

namespace RHM.Parts.P25S3
open P12S1 P12S2 Seats Orbit P25S1 Finset Classical Filter
noncomputable section
variable {n q k r : ℕ}

lemma range_iff (U : SeatTriple k r) (a : Seat k r) :
    a ∈ Set.range (tripleEmbedding U) ↔ a ∈ U.val := by
  conv => rhs; rw [← tripleEmbedding_range U]
  simp [Set.mem_range]

theorem complete_iff (U : SeatTriple k r) (x : Arr n q k r) :
    completeArrangement (tripleEmbedding U) x ↔
    ∀ p : Equiv.Perm (Seat k r), (∀ i, i ∉ U.val → p i = i) → IsSimple (x.trans p.symm) := by
  let e := tripleEmbedding U
  constructor
  · intro h p hp
    have hi (i : Fin 3) : ∃ j, e j = p (e i) := by
      apply (range_iff U _).mpr
      by_contra hn
      have he := p.injective (hp _ hn)
      exact hn (he.symm ▸ (range_iff U _).mp ⟨i,rfl⟩)
    choose g hg using hi
    have inj : Function.Injective g := by
      intro i j h
      apply e.injective
      apply p.injective
      rw [← hg, ← hg, h]
    let σ : Six := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
    have eq : seatPermutation e σ = p := by
      apply Equiv.ext; intro a
      change Equiv.Perm.viaEmbedding σ e a = _
      by_cases ha : a ∈ Set.range e
      · obtain ⟨i,rfl⟩ := ha
        rw [Equiv.Perm.viaEmbedding_apply]
        exact hg i
      · rw [Equiv.Perm.viaEmbedding_apply_of_not_mem _ _ _ ha, hp _ (mt (range_iff U a).mpr ha)]
    have hh := h σ
    change IsSimple (x.trans (seatPermutation e σ⁻¹)) at hh
    rw [map_inv,eq] at hh
    exact hh
  · intro h σ
    change IsSimple (x.trans (seatPermutation e σ⁻¹))
    rw [map_inv]
    apply h (seatPermutation e σ)
    intro i hi
    exact Equiv.Perm.viaEmbedding_apply_of_not_mem σ e i (mt (range_iff U i).mp hi)

lemma pair_iff (U : SeatTriple k r) (a b : Seat k r) :
    s(a,b) ∈ threePairs (tripleEmbedding U) ↔ a ∈ U.val ∧ b ∈ U.val ∧ a ≠ b := by
  rw [← range_iff, ← range_iff]
  let e := tripleEmbedding U
  have eq : threePairs e = {s(e 0,e 1),s(e 0,e 2),s(e 1,e 2)} := by
    simp (config := {decide := true}) [threePairs,P24S1.transp,seatMove]
  change s(a,b) ∈ threePairs e ↔ a ∈ Set.range e ∧ b ∈ Set.range e ∧ a ≠ b
  rw [eq]
  simp only [mem_insert,mem_singleton,Sym2.eq_iff]
  constructor
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    all_goals exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,by simp [e.injective.eq_iff]⟩
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,h⟩
    fin_cases i <;> fin_cases j <;> simp_all [e.injective.eq_iff]

theorem count_eq (x : SimpleArr n q k r) (a b : Seat k r) :
    completeThirdSeatCount x.val s(a,b) = C x a b := by
  symm
  unfold C completeThirdSeatCount incidenceCount
  let D := univ.filter (P25S1.Complete x a b)
  have ok (c) (hc : c ∈ D) := (mem_filter.mp hc).2
  let U (c) (hc : c ∈ D) : SeatTriple k r :=
    ⟨{a,b,c},by obtain ⟨ab,ac,bc,_⟩ := ok c hc; simp [ab,ac,bc]⟩
  apply card_bij U
  · intro c hc
    obtain ⟨ab,_,_,h⟩ := ok c hc
    simp only [mem_filter]; exact ⟨mem_univ _,(complete_iff _ _).mpr h,
      (pair_iff _ _ _).mpr ⟨by simp [U],by simp [U],ab⟩⟩
  · intro c hc d hd eq
    have m : c ∈ (U d hd).val := eq ▸ (show c ∈ (U c hc).val by simp [U])
    obtain ⟨_,ac,bc,_⟩ := ok c hc
    simpa [U,ac.symm,bc.symm] using m
  · intro V hv
    simp only [mem_filter] at hv; obtain ⟨_,h,hp⟩ := hv
    obtain ⟨ha,hb,ab⟩ := (pair_iff _ _ _).mp hp
    have ex : ∃ c ∈ V.val, c ∉ ({a,b} : Finset _) := by
      have hh : ¬ V.val ⊆ {a,b} := fun hsub => by
        have hle := card_le_card hsub
        simp [V.property,ab] at hle
      exact Finset.not_subset.mp hh
    obtain ⟨c,hc,hn⟩ := ex
    simp only [mem_insert,mem_singleton,not_or] at hn
    have eq : ({a,b,c} : Finset _) = V.val := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,ha,hb,hc]) (by simp [V.property,ab,Ne.symm hn.1,Ne.symm hn.2])
    have m : c ∈ D := by
      refine mem_filter.mpr ⟨mem_univ _,ab,Ne.symm hn.1,Ne.symm hn.2,?_⟩
      rw [eq]
      exact (complete_iff V _).mp h
    exact ⟨c,m,Subtype.ext eq⟩

theorem inactive_zero (f : State n r q → ℝ) (x : SimpleArr n q k r)
    (t : Sym2 (Seat k r)) (h : ¬ Active t x) : gradient f t x ^ 2 = 0 := by
  simp [gradient,grad,h]

abbrev Moves (n q k r : ℕ) :=
  {i : SimpleArr n q k r × Sym2 (Seat k r) // Active i.2 i.1}

theorem sum_moves (f : State n r q → ℝ)
    (Y : SimpleArr n q k r → Sym2 (Seat k r) → ℝ) :
    (∑ i : Moves n q k r, gradient f i.val.2 i.val.1 ^ 2 * Y i.val.1 i.val.2) =
    ∑ x, ∑ t, gradient f t x ^ 2 * Y x t := by
  let F := fun i : SimpleArr n q k r × Sym2 (Seat k r) =>
    gradient f i.2 i.1 ^ 2 * Y i.1 i.2
  let D := univ.filter (fun i : SimpleArr n q k r × Sym2 (Seat k r) => Active i.2 i.1)
  rw [← sum_subtype D (by simp [D] : ∀ i, i ∈ D ↔ Active i.2 i.1) F,
    show D = _ from rfl, sum_filter, ← Fintype.sum_prod_type F]
  apply sum_congr rfl
  intro i _
  by_cases h : Active i.2 i.1 <;> simp [F,h,inactive_zero f _ _]
def weight (f : State n r q → ℝ) (i : Moves n q k r) :=
  gradient f i.val.2 i.val.1 ^ 2 / rawEnergy (k := k) f

theorem card_pos (f : State n r q → ℝ) (hs : 0 < S (k := k) f) :
    0 < Fintype.card (SimpleArr n q k r) := by
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  unfold S mean at hs
  rw [hz] at hs
  simp at hs

theorem weighted (f : State n r q → ℝ) (hs : 0 < S (k := k) f)
    (Y : SimpleArr n q k r → Sym2 (Seat k r) → ℝ) :
    (∑ i : Moves n q k r, weight f i * Y i.val.1 i.val.2) = E_star f hs Y := by
  simp only [weight,div_mul_eq_mul_div,← sum_div,sum_moves f Y,
    rawEnergy_eq_card_mul_S f (card_pos f hs)]
  unfold E_star mean
  rw [div_div]

theorem move_bound {I : Type} [Fintype I] (y : I → SimpleArr n q k r)
    (t : I → Sym2 (Seat k r)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (active : ∀ i, Active (t i) (y i))
    (hn : 0 < n) (hq : 0 < q) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ i, w i * |(completeThirdSeatCount (y i).val (t i) : ℝ)/(n*q : ℝ) - (1-p)^4|) ≤
    4 * (∑ i, w i * ((Δ (y i) : ℝ)/n)) + (2*(r:ℝ)^2/n + 4*p) := by
  have rep (i : I) : ∃ a b, t i = s(a,b) :=
    Sym2.ind (f := fun z => ∃ a b, z = s(a,b)) (fun a b => ⟨a,b,rfl⟩) _
  choose a b hab using rep
  have ha (i : I) : Active s(a i,b i) (y i) := by
    rw [← hab]; exact active i
  have h := (sparseWeighted y a b w hw hw1 ha hn hq hp hp1).1
  simp_rw [hab,count_eq]
  exact h

theorem sparse_bound (f : State n r q → ℝ) (hs : 0 < S (k := k) f)
    (hn : 0 < n) (hq : 0 < q) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    E_star f hs (fun x t => |(completeThirdSeatCount x.val t : ℝ)/(n*q : ℝ) - (1-p)^4|) ≤
    4 * E_star f hs (fun x _ => (Δ x : ℝ)/n) + (2*(r:ℝ)^2/n + 4*p) := by
  have hw (i : Moves n q k r) : 0 ≤ weight f i := by
    unfold weight
    rw [rawEnergy_eq_card_mul_S f (card_pos f hs)]
    positivity
  have hw1 : ∑ i : Moves n q k r, weight f i = 1 := by
    have h := weighted f hs (fun _ _ => 1)
    simp only [mul_one,E_star] at h
    exact h.trans (div_self hs.ne')
  rw [← weighted,← weighted]
  exact move_bound (fun i : Moves n q k r => i.val.1) (fun i => i.val.2)
    (weight f) hw hw1 (fun i => i.property) hn hq hp hp1

theorem lower_of_star (f : State n r q → ℝ) (hs : 0 < S (k := k) f)
    (N u ε : ℝ) (hN : 0 < N)
    (he : E_star f hs (fun x t => |(completeThirdSeatCount x.val t : ℝ)/N - u^4|) ≤ ε) :
    N * S (k := k) f * (u^4 - ε) / 2 ≤ T₆ (k := k) f := by
  rw [← meanT6_eq]
  apply meanT6_lower_of_count_error f N u ε hN (card_pos f hs) hs
  rw [rawEnergy_eq_card_mul_S f (card_pos f hs)]
  unfold E_star mean at he
  rw [div_div] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  let F := fun x : Arr n q k r => ∑ t : Sym2 (Seat k r),
    gradientOnArr f x t ^ 2 * |(completeThirdSeatCount x t : ℝ)/N - u^4|
  let D := (univ : Finset (Arr n q k r)).filter IsSimple
  calc
    ∑ x, F x = ∑ x ∈ D, F x := by
      unfold D
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : IsSimple x <;> simp [F,h,gradientOnArr]
    _ = ∑ x : SimpleArr n q k r, F x.val := sum_subtype D (by simp [D]) F
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp [F,gradientOnArr,x.property]

open P19S1 P23S1

theorem finite (s : Parameters) (h : Regime s) (f : X s → ℝ)
    (hs : 0 < S (k := k) f) (ε : ℝ)
    (he : 4 * starValue s f (lift s k (deltaRatio s)) +
      (2*(s.r:ℝ)^2/s.n + 4*s.p) ≤ ε) :
    s.N * S (k := k) f * ((1-s.p)^4 - ε) / 2 ≤ T₆ (k := k) f := by
  apply lower_of_star f hs _ _ _ (N_pos s h)
  rw [Parameters.N,← h.small,Nat.cast_mul]
  have hn := h.size
  have hr := h.rank
  have hd : 0 < s.d := h.small.symm ▸ h.pos
  refine (sparse_bound f hs (by omega) hd (by unfold Parameters.p; positivity)
    (density_le_one s)).trans ?_
  unfold Δ
  simp_rw [delta_eq s _ (by omega) (by omega)]
  exact he

theorem sparse (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (blocks : ℕ → ℕ) (f : ∀ n, X (P n) → ℝ)
    (hp : Tendsto (fun n => (P n).p) atTop (nhds 0))
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A)
    (hj : ∀ᶠ n in atTop, ∃ hs : 0 < S (k := blocks n) (f n), ∀ hn : (0:ℝ) < (P n).N,
      J (P n).N (f n) hn hs ≤ 4*(r:ℝ)+4)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (P n).N * S (k := blocks n) (f n) * ((1-(P n).p)^4 - ε) / 2 ≤
      T₆ (k := blocks n) (f n) := by
  let W := fun n (F : X (P n) → ℝ) =>
    starValue (k := blocks n) (P n) (f n) (lift (P n) (blocks n) F)
  let e := fun n => W n (deltaRatio (P n))
  have reg := eventually_regime r hr P hp hu
  have he : Tendsto e atTop (nhds 0) := by
    apply sparse_delta r hr P W (4*r+4) (4*r) hp
    filter_upwards [hu,reg,hj] with n u h j
    refine ⟨u.1,u.2.1,h,?_⟩
    obtain ⟨hs,j⟩ := j
    rw [← u.2.1] at j ⊢
    exact star_admissible (P n) h (f n) hs (j _)
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let B := fun n : ℕ => 4*|e n| + (2*(r:ℝ)^2*(n:ℝ)⁻¹ + 4*(P n).p)
  have hb : Tendsto B atTop (nhds 0) := by
    apply sparseLimit B (fun n => |e n|) (fun n => (P n).p) (fun n => (n:ℝ)⁻¹)
      r _ (fun _ => le_rfl) (by simpa using he.abs) hp hi
    intro n
    unfold B Parameters.p
    positivity
  filter_upwards [hu,reg,hj,hb.eventually (gt_mem_nhds hε)] with n u h j b
  apply finite (P n) h (f n) (Classical.choose j)
  rw [u.1,u.2.1,div_eq_mul_inv]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self (e n)) (by norm_num)) le_rfl) b.le

end
end RHM.Parts.P25S3
