import RHM.Parts.P23S1
import RHM.Parts.P19S1

/-! Normalized sparse occupancy estimates for the gradient-weighted seat law. -/
namespace RHM.Parts.P23S1
open Finset P12S1 P19S1 P19S2 Seats
open scoped Matrix.L2OpNorm
noncomputable section
variable (s : Parameters) {k : ℕ}

theorem delta_eq (x : X s) (hr : 0 < s.r) (hn : s.r-1 ≤ s.n) :
    (stateDelta x : ℝ) = Delta s x := by
  letI := inhabitedSets s hn
  have eq (I : Sets s (s.r-1)) :
      (codeg (stateEdges x) I.val : ℝ) = Codegree.Y I.val x := by
    rw [codeg_eq_edgeCount x _ (by have := (mem_powersetCard.mp I.property).2; omega)]
    rfl
  rw [Delta,dif_pos hn]
  apply le_antisymm
  · obtain ⟨I,m,hi⟩ := Finset.exists_mem_eq_sup _
      (show (powersetCard (s.r-1) (univ : Finset (Fin s.n))).Nonempty from
        ⟨(Classical.arbitrary (Sets s (s.r-1))).val,(Classical.arbitrary (Sets s (s.r-1))).property⟩)
      (codeg (stateEdges x))
    unfold stateDelta maxCodeg
    rw [hi]
    exact (eq ⟨I,m⟩).le.trans (le_rootMax (fun z (J : Sets s (s.r-1)) =>
      Codegree.Y J.val z) x ⟨I,m⟩)
  · obtain ⟨I,hi⟩ := rootMax_attains (fun z (J : Sets s (s.r-1)) => Codegree.Y J.val z) x
    rw [← hi,← eq I]
    exact Nat.cast_le.mpr (codeg_le_maxCodeg _ (mem_powersetCard.mp I.property).2)

theorem labeled_bounds (hd : s.d = s.q) (hr : 2 ≤ s.r) (hn : s.r ≤ s.n)
    (z : ArrS s k) :
    let u := Delta s (family z.val z.property) / s.n + s.p
    (0 ≤ phi s z ∧ phi s z ≤ 2 * u) ∧ (0 ≤ gamma s z ∧ gamma s z ≤ u) := by
  have size : Fintype.card (Seat k s.r) = s.N := by
    rw [seat_count z,hd]; rfl
  have card : (Fintype.card (Seat k s.r) : ℝ) = s.n * (s.d : ℝ) := by
    exact_mod_cast seat_count z
  have hp : 0 ≤ s.p := by unfold Parameters.p; positivity
  let x := family z.val z.property
  have code : ∀ I : Finset (Fin s.n), I.card = s.r-1 →
      codeg (stateEdges x) I ≤ stateDelta x := maxCodeg_spec _ _
  have hf := normF_div_le (labeled_seating z) code hp (density_le_one s)
    (by omega : 0 < s.n) card
  have hg := normG_div_le (labeled_seating z) code hp (by omega : 0 < s.n) card
  rw [size,delta_eq s x (by omega) (by omega),mul_div_assoc,← mul_add] at hf
  rw [size,delta_eq s x (by omega) (by omega),one_mul,one_mul] at hg
  exact ⟨⟨div_nonneg (norm_nonneg _) (Nat.cast_nonneg _),hf⟩,
    ⟨div_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (Nat.cast_nonneg _),hg⟩⟩

end
end RHM.Parts.P23S1

namespace RHM.Parts.P23S1
open Finset Filter P12S1 P19S1 Seats
noncomputable section

variable {s : Parameters} {k : ℕ} {f : X s → ℝ}

def starAvg (f : X s → ℝ) (hs : 0 < S (k := k) f) (F : ArrS s k → ℝ) :=
  E_star f hs (fun z _ => F z)

lemma starAvg_nonneg (hs : 0 < S (k := k) f) {F : ArrS s k → ℝ} (hf : ∀ z, 0 ≤ F z) :
    0 ≤ starAvg f hs F :=
  div_nonneg (div_nonneg (sum_nonneg fun z _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (hf z)) (Nat.cast_nonneg _)) hs.le

lemma starAvg_bound (hs : 0 < S (k := k) f) (F G : ArrS s k → ℝ) (a b : ℝ)
    (hf : ∀ z, F z ≤ a * G z + b) :
    starAvg f hs F ≤ a * starAvg f hs G + b := by
  unfold starAvg E_star
  rw [div_le_iff₀ hs, add_mul, mul_assoc, div_mul_cancel₀ _ hs.ne']
  unfold S
  rw [← P20S2.mean_const_mul, ← P20S2.mean_const_mul, ← P20S2.mean_add]
  apply P20S2.mean_le_mean
  intro z
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  exact (mul_le_mul_of_nonneg_left (hf z) (sq_nonneg (gradient f t z))).trans (le_of_eq (by ring))

def deltaRatio (s : Parameters) (x : X s) := Delta s x / s.n

/-- Finite estimates for the two separate error terms and for (trace).
The root supremum is inside each summand of the star law. -/
theorem star_bounds (h : Regime s) (hs : 0 < S (k := k) f) :
    let u := starAvg f hs (lift s k (deltaRatio s)) + s.p
    starAvg f hs (phi s) ≤ 2 * u ∧ starAvg f hs (gamma s) ≤ u ∧
      starAvg f hs (traceTest s) ≤ 3 * u := by
  have b := labeled_bounds (k := k) s h.small h.rank h.size
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [mul_add]
    apply starAvg_bound
    intro z
    rw [← mul_add]
    exact (b z).1.2
  · simpa only [one_mul] using starAvg_bound hs (gamma s) (lift s k (deltaRatio s))
      1 s.p (fun z => by rw [one_mul]; exact (b z).2.2)
  · rw [mul_add]
    apply starAvg_bound
    intro z
    rw [traceTest_eq]
    unfold lift deltaRatio
    linarith only [(b z).1.2,(b z).2.2]

/-- Use the raw quotient on the whole sequence. Only the eventual
positive-mass tail is used in the limit. -/
def starValue (s : Parameters) (f : X s → ℝ) (F : ArrS s k → ℝ) :=
  Observables.law (fun z (t : Sym2 (Seat k s.r)) => gradient f t z) F

theorem starValue_eq (hs : 0 < S (k := k) f) (F : ArrS s k → ℝ) :
    starValue s f F = starAvg f hs F := rfl

/-- Sparse limit for the actual labeled arrangements. The number of blocks
may vary with n; no assumption on the distribution of the maximizing root. -/
theorem sparse_star (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (blocks : ℕ → ℕ) (f : ∀ n, X (P n) → ℝ)
    (hp : Tendsto (fun n => (P n).p) atTop (nhds 0))
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A)
    (hj : ∀ᶠ n in atTop, ∃ hs : 0 < S (k := blocks n) (f n), ∀ hn : (0:ℝ) < (P n).N,
      J (P n).N (f n) hn hs ≤ 4*(r:ℝ)+4) :
    Tendsto (fun n => starValue (k := blocks n) (P n) (f n) (traceTest (P n))) atTop (nhds 0) ∧
    Tendsto (fun n => starValue (k := blocks n) (P n) (f n) (phi (P n))) atTop (nhds 0) ∧
    Tendsto (fun n => starValue (k := blocks n) (P n) (f n) (gamma (P n))) atTop (nhds 0) := by
  let W := fun n (F : X (P n) → ℝ) => starValue (k := blocks n) (P n) (f n) (lift (P n) (blocks n) F)
  have reg := eventually_regime r hr P hp hu
  have lim : Tendsto (fun n => W n (deltaRatio (P n)) + (P n).p) atTop (nhds 0) := by
    have t : Tendsto (fun n => W n (deltaRatio (P n))) atTop (nhds 0) := by
      apply sparse_delta r hr P W (4*r+4) (4*r) hp
      filter_upwards [hu,reg,hj] with n u h j
      refine ⟨u.1,u.2.1,h,?_⟩
      obtain ⟨hs,j⟩ := j
      rw [← u.2.1] at j ⊢
      exact star_admissible (P n) h (f n) hs (j _)
    simpa only [add_zero] using t.add hp
  have scale (c : ℝ) : Tendsto (fun n => c * (W n (deltaRatio (P n)) + (P n).p))
      atTop (nhds 0) := by simpa only [mul_zero] using lim.const_mul c
  refine ⟨squeeze_zero' ?_ ?_ (scale 3), squeeze_zero' ?_ ?_ (scale 2),
    squeeze_zero' ?_ ?_ lim⟩
  · filter_upwards [reg,hj] with n h j
    obtain ⟨hs,_⟩ := j
    apply starAvg_nonneg hs
    intro z
    rw [traceTest_eq]
    have b := labeled_bounds _ h.small h.rank h.size z
    exact add_nonneg b.1.1 b.2.1
  · filter_upwards [reg,hj] with n h j
    exact (star_bounds h (Classical.choose j)).2.2
  · filter_upwards [reg,hj] with n h j
    exact starAvg_nonneg (Classical.choose j) (fun z => (labeled_bounds _ h.small h.rank h.size z).1.1)
  · filter_upwards [reg,hj] with n h j
    exact (star_bounds h (Classical.choose j)).1
  · filter_upwards [reg,hj] with n h j
    exact starAvg_nonneg (Classical.choose j) (fun z => (labeled_bounds _ h.small h.rank h.size z).2.1)
  · filter_upwards [reg,hj] with n h j
    exact (star_bounds h (Classical.choose j)).2.1

end
end RHM.Parts.P23S1
