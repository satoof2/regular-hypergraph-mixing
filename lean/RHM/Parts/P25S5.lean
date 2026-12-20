import RHM.Occupancy
import RHM.ThirdSeat
import RHM.Parts.P25S3
import RHM.Squares
import RHM.Parts.P28S3

namespace RHM.Parts.P25S5
open P12S1 P12S2 Seats Orbit P19S1 P23S1 P25S2 Finset Filter MatrixBounds
open scoped Matrix.L2OpNorm
noncomputable section
variable {k : ℕ} (s : Parameters)

def extra := Real.sqrt (2*(s.r:ℝ)^2/s.n)

lemma clock (h : Regime s) : (s.N : ℝ) = Squares.N s.n s.d := by
  rw [Parameters.N, Nat.cast_mul, ← h.small]; rfl

lemma normalized (h : Regime s) (f : X s → ℝ) (hs : 0 < S (k := k) f) :
    cost f (fun y : ArrS s k => ‖base y s.p‖ +
      √(2*(s.r:ℝ)^2*s.d*(s.n*s.d))) / (s.N * S (k := k) f) =
      starAvg f hs (phi s) + extra s := by
  have hd : 0 < s.d := h.small.symm ▸ h.pos
  have hn := n_pos s h
  have he := scale_eq (r := s.r) hn hd 0
  simp only [traceScale,zero_mul,Real.sqrt_zero,zero_add] at he
  rw [mul_comm (s.N:ℝ), ← div_div, ← mass_eq]
  unfold starAvg
  rw [← mass_star f hs (phi s), sum_div]
  have e := mass_one f hs
  conv => rhs; rhs; rw [← one_mul (extra s), ← e, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add, mul_div_assoc, he, add_div]
  have hN := N_pos s h
  rw [show (s.n:ℝ)*s.d = s.N from (clock s h).symm, mul_div_cancel_left₀ _ hN.ne']
  rfl

def dev (f : X s → ℝ) (k : ℕ) := starValue s f (lift s k (deltaRatio s))

def budget (t : ℝ) := ThirdSeat.error
  (4*t + (2*(s.r:ℝ)^2/s.n + 4*s.p)) (4*(2*(t+s.p)+extra s))

private theorem combine {N S p A B T Z x y : ℝ}
    (hN : 0 < N) (hs : 0 < S) (hp : p ≤ 1/2) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (l : N*S*((1-p)^4-A)/2 ≤ T) (u : T ≤ (1-p)^2*Z + 2*B)
    (e : B/(N*S) = x) (v : x ≤ y) :
    (1-p)^2 - ThirdSeat.error A (4*y) ≤ 2*Z/(N*S) := by
  have z := ThirdSeat.seat (mul_pos hN hs) (show 1/2 ≤ 1-p by linarith only [hp])
    ha hb (show N*S*((1-p)^4-A) ≤ 2*T by linarith only [l]) u
  rw [mul_div_assoc, e] at z
  unfold ThirdSeat.error at *
  linarith only [z,v]


theorem finite (h : Regime s) (f : X s → ℝ) (hs : 0 < S (k := k) f)
    {t : ℝ} (ht : 0 ≤ t) (hd : dev s f k ≤ t) :
    (1-s.p)^2 - budget s t ≤ 2*Z₀ (k := k) f/(Squares.N s.n s.d*S (k := k) f) := by
  let B := cost f (fun y : ArrS s k => ‖base y s.p‖ +
      √(2*(s.r:ℝ)^2*s.d*(s.n*s.d)))
  let a := 4*t + (2*(s.r:ℝ)^2/s.n + 4*s.p)
  have hp : 0 ≤ s.p := by unfold Parameters.p; positivity
  have l := P25S3.finite s h f hs a (by
    exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) le_rfl)
  have u := upper (k := k) f h.rank s.p (fun y => ‖base y s.p‖) (fun _ => normBound_l2_opNorm _)
  have b : 0 ≤ B := cost_nonneg f (fun _ => by positivity)
  unfold dev at hd
  rw [starValue_eq hs] at hd
  have v : starAvg f hs (phi s) ≤ 2*(t+s.p) :=
    (Occupancy.star_bounds h hs).1.trans
      (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by norm_num))
  rw [← clock s h]
  exact combine (N_pos s h) hs h.density (show 0 ≤ a by unfold a; positivity)
    b l u (normalized s h f hs) (add_le_add v le_rfl)

/-- At a fixed vertex count select a violating law, if any. Missing
sizes have zero moments, so the sparse recurrence still holds. -/
theorem uniform_delta (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (hn : Tendsto (fun i => (P i).n) atTop atTop)
    (hp : Tendsto (fun i => (P i).p) atTop (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in atTop, (P i).r = r → Regime (P i) →
      ∀ W, Admissible (P i) W (4*r+4) (4*r) → W (deltaRatio (P i)) ≤ t := by
  classical
  let bad (n : ℕ) := ∃ i, (P i).n = n ∧ (P i).r = r ∧ Regime (P i) ∧
    ∃ W, Admissible (P i) W (4*r+4) (4*r) ∧ t < W (deltaRatio (P i))
  let pick (n : ℕ) (h : bad n) := Classical.choose_spec h
  let R (l n : ℕ) : ℝ := if h : bad n then
    (pick n h).2.2.2.choose (P19S1.M (P h.choose) l) else 0
  have lim : Tendsto (R (r-1)) atTop (nhds 0) := by
    apply sparse_limit r hr
    · apply Metric.tendsto_nhds.mpr
      intro ε he
      obtain ⟨j,hj⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp ε he)
      filter_upwards [eventually_gt_atTop (∑ i ∈ range j, (P i).n)] with n big
      unfold R
      split
      next h =>
        have a := pick n h
        rw [weighted_one _ a.2.2.1 a.2.2.2.choose_spec.1]
        apply hj
        by_contra! lt
        have le := single_le_sum (f := fun i => (P i).n) (s := range j)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
        exact (not_le_of_gt big) (a.1 ▸ le : n ≤ _)
      next => simpa using he
    · intro l _ hl
      refine ⟨4*r+4,4 * ((r-(l+1)).factorial:ℝ),2*r,4*r,?_⟩
      filter_upwards [eventually_ge_atTop (l+1)] with n hn'
      by_cases h : bad n
      · simp only [R,dif_pos h]
        have a := pick n h
        have b := weighted_step _ a.2.2.1 a.2.2.2.choose_spec.1
          (l := l) (by rw [a.2.1]; exact hl)
        simp only [a.2.1,a.1] at b
        exact b
      · simp only [R,dif_neg h,mul_zero]
        have hl' := Real.log_nonneg (show (1:ℝ) ≤ n.choose (l+1) by
          exact_mod_cast Nat.choose_pos hn')
        unfold Drift.cost
        exact ⟨le_rfl,by positivity⟩
  filter_upwards [hn.eventually (lim.eventually (gt_mem_nhds ht))] with i hi
  intro er h W hw
  apply le_of_not_gt
  intro hfail
  have bad' : bad (P i).n := ⟨i,rfl,er,h,W,hw,hfail⟩
  change R (r-1) (P i).n < t at hi
  simp only [R,dif_pos bad'] at hi
  have a := pick _ bad'
  rw [show r-1 = (P bad'.choose).r-1 by rw [a.2.1], show P19S1.M (P bad'.choose) ((P bad'.choose).r-1) =
    deltaRatio (P bad'.choose) from funext (P19S1.last _ a.2.2.1.rank
      (by have := a.2.2.1.size; omega))] at hi
  exact (not_le_of_gt hi) a.2.2.2.choose_spec.2.le

open Pairs

/-- The small-J field of GapLower.Inputs on the smaller degree. -/
def SeatBound (s : Parameters) (a : ℝ) : Prop :=
  ∀ (hN : 0 < Squares.N (reduced s).n (reduced s).d)
    (f : P19S1.X (reduced s) → ℝ) (hs : 0 < S (k := s.N/s.r) f),
    J (Squares.N (reduced s).n (reduced s).d) f hN hs ≤ 4*((reduced s).r:ℝ)+4 →
    (1-(reduced s).p)^2-a ≤ 2*Z₀ (k := s.N/s.r) f /
      (Squares.N (reduced s).n (reduced s).d*S (k := s.N/s.r) f)

theorem sparse {r : ℕ} (F : AsymptoticFamily r)
    (hp : Tendsto (fun i => (F.params i).p) atTop (nhds 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ a : ℝ, 0 ≤ a ∧ a ≤ ε ∧ SeatBound (F.params i) a := by
  let P := fun i => reduced (F.params i)
  have hr : 2 ≤ r := (F.fixed_r 0) ▸ (F.feasible 0).uniformity
  have er (i) : (P i).r = r := F.fixed_r i
  have eq (i) : (P i).q = (F.params i).q := by
    change min (F.params i).q ((F.params i).D-(F.params i).q) = _
    exact min_eq_left (by unfold Parameters.q; omega)
  have p : Tendsto (fun i => (P i).p) atTop (nhds 0) := by
    apply hp.congr
    intro i
    simp only [Parameters.p,eq]
    rfl
  have hn : Tendsto (fun i => (P i).n) atTop atTop := F.grows
  have reg : ∀ᶠ i in atTop, Regime (P i) := by
    have big := (tendsto_natCast_atTop_atTop.comp hn : Tendsto
      (fun i => ((P i).n:ℝ)) atTop atTop).eventually
        (eventually_ge_atTop (4*((r-1:ℕ):ℝ)/Vertex.c r))
    filter_upwards [big,hn.eventually (eventually_ge_atTop r),
      p.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i b n d
    have hf := reduced_feasible _ (F.feasible i)
    obtain ⟨x,_,_⟩ := hf.two_states
    refine ⟨(eq i).symm,(sizes _ hf).2,hf.uniformity,by rw [er]; exact n,
      d.le,(P i).A_pos hf x,?_⟩
    rw [er,mul_comm (Vertex.c r)]
    exact (div_le_iff₀ (Vertex.c_pos hr)).mp b
  let t := ε/128
  have ht : 0 < t := by unfold t; positivity
  have small : Tendsto (fun i => 2*(r:ℝ)^2/((P i).n:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inverse_atTop_nhds_zero_nat.comp hn).const_mul (2*(r:ℝ)^2))
  have sq := small.sqrt
  rw [Real.sqrt_zero] at sq
  filter_upwards [reg, uniform_delta r hr P hn p ht, small.eventually (gt_mem_nhds ht),
    sq.eventually (gt_mem_nhds ht),p.eventually (gt_mem_nhds ht)] with i h u l m d
  refine ⟨ε,he.le,le_rfl,?_⟩
  intro hN f hs hj
  have j : J (P i).N f (N_pos _ h) hs ≤ 4*((P i).r:ℝ)+4 := by
    simp only [J,clock _ h]
    exact hj
  have w := star_admissible (P i) h f hs j
  specialize u (er i) h
  rw [← er i] at u
  have b : dev (P i) f ((F.params i).N/(F.params i).r) ≤ t := u _ w
  refine le_trans (sub_le_sub_left ?_ _) (finite _ h f hs ht.le b)
  unfold budget ThirdSeat.error extra
  rw [er]
  change √(2*(r:ℝ)^2/((P i).n:ℝ)) < t at m
  linarith only [l,m,d,show 128*t = ε by unfold t; ring,ht]

end
end RHM.Parts.P25S5
