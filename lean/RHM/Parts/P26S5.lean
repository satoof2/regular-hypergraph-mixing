import RHM.Parts.P25S5
import RHM.Parts.P25S2
import RHM.Parts.P26S2
import RHM.GapLower
import RHM.Occupancy
import RHM.Parts.P20S2

namespace RHM.Parts.P26S5
open Finset P12S1 P12S2 Seats MatrixBounds P26S2 P23S1 Filter
open scoped Matrix.L2OpNorm Topology
noncomputable section
variable (s : Parameters) {k : ℕ}
local notation "X" => State s.n s.r s.d
local notation "Z" => SimpleArr s.n s.d k s.r
local notation "N₀" => Squares.N s.n s.d

abbrev Roots := {R : Finset (Fin s.n) // R.card + 1 = s.r-1}
def rootNorm (x : Z) := ⨆ R : Roots s, ‖seatG s x R.val‖
def exception (n r : ℕ) := Real.sqrt (2*(r:ℝ)^2/n)
def budget (n r : ℕ) (g : ℝ) := 4*((r:ℝ)-1)*(g + exception n r)

theorem budget_nonneg {n r : ℕ} (hr : 2 ≤ r) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ budget n r g := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  unfold budget exception
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by positivity)

theorem N_eq (hd : s.d = s.q) : (s.N : ℝ) = N₀ := by
  simp [Parameters.N,Squares.N,hd]

theorem exception_eq (hN : 0 < N₀) :
    Real.sqrt ((2*(s.r:ℝ)^2*s.d) * N₀) = N₀ * exception s.n s.r := by
  unfold Squares.N at *
  have hn : (s.n:ℝ) ≠ 0 := left_ne_zero_of_mul hN.ne'
  unfold exception
  rw [← Real.sqrt_sq hN.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le]
  congr 1
  field_simp
  ring

def localS (f : X → ℝ) (x : Z) := ∑ t, gradient f t x ^ 2

theorem point (hr : 2 ≤ s.r) (hp : 0 ≤ s.p) (hN : 0 < N₀)
    (f : X → ℝ) (x : Z) :
    -(s.p * ∑ a, z f x a ^ 2) -
      2*((s.r:ℝ)-1)*((rootNorm s x + N₀ * exception s.n s.r) * localS s f x)
        ≤ matchingM f x := by
  have hn : 0 ≤ rootNorm s x := Real.iSup_nonneg fun _ => norm_nonneg _
  have hg (R : Finset (Fin s.n)) (hR : R.card = s.r-2) :
      NormBound (Gmat (P25S1.edges x) s.p (label x) R) (rootNorm s x) := by
    let u : Roots s := ⟨R,by omega⟩
    exact (normBound_l2_opNorm (seatG s x R)).mono
      (le_ciSup (Set.finite_range (fun v : Roots s => ‖seatG s x v.val‖)).bddAbove u)
  have h := neg_le_of_abs_le (matchingM_shared f x s.p _ hn hg)
  simp only [csq,cdot,← sq,P14S4.orientedSquares] at h
  rw [show (s.n:ℝ)*s.d = N₀ from rfl,exception_eq s hN] at h
  have pos := mul_nonneg hp (show 0 ≤ ∑ B : Fin k,
    (∑ a ∈ seatsOf Prod.fst B, z f x a)^2 from sum_nonneg fun _ _ => sq_nonneg _)
  unfold localS
  linarith only [h,pos]


theorem star_mul (f : X → ℝ) (hs : 0 < S (k := k) f) (H : Z → ℝ) :
    mean (fun x => H x * localS s f x) = starValue s f H * S (k := k) f := by
  unfold starValue Observables.law
  rw [show Observables.mass (fun x (t : Sym2 (Seat k s.r)) => gradient f t x) =
    S (k := k) f from rfl,div_mul_cancel₀ _ hs.ne']
  simp only [localS,← sum_mul,mul_comm (H _)]

theorem averaged (hd : s.d = s.q) (hr : 2 ≤ s.r) (hp : 0 ≤ s.p) (hN : 0 < N₀)
    (f : X → ℝ) (hs : 0 < S (k := k) f) {g : ℝ}
    (hg : starValue (k := k) s f (gamma s) ≤ g) :
    -(s.p * Z₀ (k := k) f) - budget s.n s.r g * (N₀ * S (k := k) f) / 2 ≤
      M (k := k) f := by
  have h := P20S2.mean_le_mean (point s (k := k) hr hp hN f)
  have e (x : Z) : (rootNorm s x + N₀ * exception s.n s.r) * localS s f x =
      N₀ * (gamma s x * localS s f x) + (N₀ * exception s.n s.r) * localS s f x := by
    change _ = N₀ * (rootNorm s x / s.N * _) + _
    rw [N_eq s hd]
    field_simp
    ring
  simp only [e,← neg_mul,P20S2.mean_sub,P20S2.mean_add,
    P20S2.mean_const_mul,star_mul s f hs (gamma s),mean_matchingM] at h
  have es : mean (localS s (k := k) f) = S (k := k) f := rfl
  rw [es] at h
  refine le_trans ?_ h
  change _ ≤ -s.p * Z₀ (k := k) f - _
  have hr' : (1:ℝ) ≤ s.r := by exact_mod_cast (show 1 ≤ s.r by omega)
  have mono := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (sub_nonneg.mpr hr') (mul_pos hN hs).le)
  unfold budget
  linarith only [mono]

def Shared (k : ℕ) (hN : 0 < N₀) (b : ℝ) : Prop :=
  ∀ (f : X → ℝ) (hs : 0 < S (k := k) f), J N₀ f hN hs ≤ 4*(s.r:ℝ)+4 →
    -(s.p * Z₀ (k := k) f) - b * (N₀ * S (k := k) f) / 2 ≤ M (k := k) f

def UniformG (k : ℕ) (hN : 0 < N₀) (g : ℝ) : Prop :=
  ∀ (f : X → ℝ) (hs : 0 < S (k := k) f), J N₀ f hN hs ≤ 4*(s.r:ℝ)+4 →
    starValue (k := k) s f (gamma s) ≤ g

theorem shared (hd : s.d = s.q) (hr : 2 ≤ s.r) (hp : 0 ≤ s.p) (hN : 0 < N₀)
    {g : ℝ} (hg : UniformG s k hN g) :
    Shared s k hN (budget s.n s.r g) :=
  fun f hs hj => averaged s hd hr hp hN f hs (hg f hs hj)

theorem inputs (hd : s.d = s.q) (hr : 2 ≤ s.r) (hq : 1 ≤ s.d)
    (hn : 3+s.r*s.r+4*s.r ≤ s.n) (hN : 0 < N₀) (hp : 0 ≤ s.p) (hu : s.p ≤ 1/2)
    {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hG : UniformG s k hN g)
    (seat : ∀ (f : X → ℝ) (hs : 0 < S (k := k) f), J N₀ f hN hs ≤ 4*(s.r:ℝ)+4 →
      (1-s.p)^2-a ≤ 2*Z₀ (k := k) f/(N₀*S (k := k) f)) :
    GapLower.Inputs s k a (budget s.n s.r g) :=
  ⟨hd,hr,hq,hn,hN,hp,hu,ha,budget_nonneg hr hg,seat,shared s hd hr hp hN hG⟩


/-- A statewise envelope for all roots, with a common bound on its star mean. -/
def TraceBudget (k : ℕ) (hN : 0 < N₀) (e : ℝ) : Prop :=
  ∀ (f : X → ℝ) (hs : 0 < S (k := k) f), J N₀ f hN hs ≤ 4*(s.r:ℝ)+4 →
    ∃ T : SimpleArr s.n s.d k s.r → ℝ, (∀ x, 0 ≤ T x) ∧
      (∀ x (R : Roots s), traceFour (seatG s x R.val) / N₀^4 ≤ T x) ∧
      starValue s f T ≤ e

theorem interior_norm (hd : s.d = s.q) (hN : 0 < N₀) {e : ℝ}
    (ht : TraceBudget s k hN e) : UniformG s k hN (√(√e)) := by
  intro f hs hj
  obtain ⟨T,hT,hR,he⟩ := ht f hs hj
  have hw (x : Z) : 0 ≤ P25S2.mass f x := by
    unfold P25S2.mass
    exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hs.le
  have eq (F : Z → ℝ) : starValue s f F = ∑ x, P25S2.mass f x * F x :=
    (P25S2.mass_star f hs F).symm
  rw [eq] at he ⊢
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (show gamma s x ≤ √(√(T x)) from ?_) (hw x)) ?_
  · unfold gamma
    rw [N_eq s hd]
    exact Occupancy.normalized_root_le (fun R : Roots s => seatG s x R.val)
      (fun R => Gmat_symm s.p R.val) hN (hR x)
  · exact (weighted_fourth_root_le univ (P25S2.mass f) T (fun x _ => hw x)
      (P25S2.mass_one f hs) (fun x _ => hT x)).trans
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he))

theorem interior (hd : s.d = s.q) (hr : 2 ≤ s.r) (hp : 0 ≤ s.p) (hN : 0 < N₀)
    {e : ℝ} (ht : TraceBudget s k hN e) :
    0 ≤ budget s.n s.r (√(√e)) ∧ Shared s k hN (budget s.n s.r (√(√e))) :=
  ⟨budget_nonneg hr (by positivity),shared s hd hr hp hN (interior_norm s hd hN ht)⟩

theorem budget_limit (r : ℕ) (g : ℕ → ℝ) (hg : Tendsto g atTop (nhds 0)) :
    Tendsto (fun n => budget n r (g n)) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => exception n r) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using (tendsto_const_div_atTop_nhds_zero_nat
      (2*(r:ℝ)^2)).sqrt
  simpa only [budget,add_zero,mul_zero] using (hg.add h).const_mul (4*((r:ℝ)-1))


open Pairs

def SharedBound (b : ℝ) : Prop :=
  ∀ hN, Shared (reduced s) (s.N/s.r) hN b

lemma reduced_small : (reduced s).d = (reduced s).q := by
  change s.q = min s.q (s.D-s.q)
  exact (min_eq_left (by unfold Parameters.q; omega)).symm

lemma reduced_density : (reduced s).p = s.p := by
  simp only [Parameters.p,← reduced_small]
  rfl

lemma exception_limit (r : ℕ) :
    Tendsto (fun n => exception n r) atTop (nhds 0) := by
  simpa only [Real.sqrt_zero] using (tendsto_const_div_atTop_nhds_zero_nat
    (2*(r:ℝ)^2)).sqrt

theorem sparse {r : ℕ} (F : AsymptoticFamily r)
    (hp : Tendsto (fun i => (F.params i).p) atTop (nhds 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ b : ℝ, 0 ≤ b ∧ b ≤ ε ∧ SharedBound (F.params i) b := by
  let P := fun i => reduced (F.params i)
  have hr : 2 ≤ r := (F.fixed_r 0) ▸ (F.feasible 0).uniformity
  have er (i) : (P i).r = r := F.fixed_r i
  have p : Tendsto (fun i => (P i).p) atTop (nhds 0) :=
    hp.congr fun i => (reduced_density _).symm
  have hn : Tendsto (fun i => (P i).n) atTop atTop := F.grows
  have reg : ∀ᶠ i in atTop, P19S1.Regime (P i) := by
    have big := (tendsto_natCast_atTop_atTop.comp hn : Tendsto
      (fun i => ((P i).n:ℝ)) atTop atTop).eventually
        (eventually_ge_atTop (4*((r-1:ℕ):ℝ)/Vertex.c r))
    filter_upwards [big,hn.eventually (eventually_ge_atTop r),
      p.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i b n d
    have hf := reduced_feasible _ (F.feasible i)
    obtain ⟨x,_,_⟩ := hf.two_states
    refine ⟨reduced_small _,(sizes _ hf).2,hf.uniformity,by rw [er]; exact n,
      d.le,(P i).A_pos hf x,?_⟩
    rw [er,mul_comm (Vertex.c r)]
    exact (div_le_iff₀ (Vertex.c_pos hr)).mp b
  have hr1 : (1:ℝ) < r := by exact_mod_cast hr
  let t := ε / (12*((r:ℝ)-1))
  have ht : 0 < t := div_pos he (mul_pos (by norm_num) (sub_pos.mpr hr1))
  filter_upwards [reg,P25S5.uniform_delta r hr P hn p ht,
    ((exception_limit r).comp hn).eventually (gt_mem_nhds ht),
    p.eventually (gt_mem_nhds ht)] with i h u v w
  refine ⟨budget (P i).n (P i).r (2*t),budget_nonneg h.rank (by positivity),?_,?_⟩
  · unfold budget
    rw [er]
    change exception (P i).n r < t at v
    have et : t * (12*((r:ℝ)-1)) = ε := div_mul_cancel₀ _ (mul_pos (by norm_num) (sub_pos.mpr hr1)).ne'
    linarith only [et,mul_le_mul_of_nonneg_left v.le (sub_pos.mpr hr1).le]
  · intro hN
    apply shared (P i) h.small h.rank (by unfold Parameters.p; positivity) hN
    intro f hs hj
    have j : J (P i).N f (P19S1.N_pos _ h) hs ≤ 4*((P i).r:ℝ)+4 := by
      simp only [J,N_eq _ h.small]
      exact hj
    have adm := P19S1.star_admissible (P i) h f hs j
    rw [show (4:ℝ)*(P i).r = 4*r by rw [er]] at adm
    refine (star_bounds h hs).2.1.trans ?_
    exact (add_le_add (u (er i) h _ adm) w.le).trans_eq (two_mul _).symm


/-- Uniform trace input left to the interior pattern estimates. -/
def TraceControl (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ e : ℝ, 0 < e → ∃ m : ℕ,
    ∀ a : Parameters, a.r = r → Feasible a → m ≤ a.n → η ≤ a.p →
      ∀ hN, TraceBudget (reduced a) (a.N/a.r) hN e

theorem interior_control {r : ℕ} (h : TraceControl r) (η : ℝ) (hη : 0 < η)
    (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Parameters, a.r = r → Feasible a → m ≤ a.n → η ≤ a.p →
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ ε ∧ SharedBound a b := by
  let t := ε / (8*((r:ℝ)+1))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨m,hm⟩ := h η hη (t^4) (by positivity)
  obtain ⟨l,hl⟩ := eventually_atTop.1 ((exception_limit r).eventually (gt_mem_nhds ht))
  refine ⟨max m l,?_⟩
  intro a er ha hn hp
  have hr := ha.uniformity
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hv : exception a.n r < t := hl a.n (le_of_max_le_right hn)
  refine ⟨budget a.n a.r t,budget_nonneg hr ht.le,?_,?_⟩
  · unfold budget
    rw [er]
    have et : t * (8*((r:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [et,ht,mul_le_mul_of_nonneg_left hv.le (sub_nonneg.mpr hr')]
  · intro hN
    have hT := hm a er ha (le_of_max_le_left hn) hp hN
    have b := (interior (reduced a) (reduced_small _) hr
      (by rw [reduced_density]; exact hη.le.trans hp) hN hT).2
    rw [show √(√(t^4)) = t by
      rw [show t^4 = (t^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq ht.le]] at b
    exact b


/-- A concrete sufficient condition for TraceBudget from the 16 rooted
monomials. The envelope E may depend on f and the arrangement, but must
control every root simultaneously. -/
theorem trace_of_patterns {n m d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hN : 0 < Squares.N n d) (small : d = (Parameters.mk n (m+1) d).q)
    {e : ℝ}
    (h : ∀ (f : State n (m+1) d → ℝ) (hs : 0 < S (k := k) f),
      J (Squares.N n d) f hN hs ≤ 4*((m+1:ℕ):ℝ)+4 →
      ∃ E : SimpleArr n d k (m+1) → ℝ, (∀ x, 0 ≤ E x) ∧
        (∀ x (R : Finset (Fin n)), R.card+1=m →
          P23S3.GError x R (Parameters.mk n (m+1) d).p (E x)) ∧
        starValue ⟨n,m+1,d⟩ f E ≤ e) :
    TraceBudget ⟨n,m+1,d⟩ k hN
      (P23S3.cost n (m+1) (m-1) (Parameters.mk n (m+1) d).p (16*e)) := by
  let a : Parameters := ⟨n,m+1,d⟩
  intro f hs hj
  obtain ⟨E,he,hg,hm⟩ := h f hs hj
  let T := fun x => P23S3.cost n (m+1) (m-1) a.p (16*E x)
  refine ⟨T,fun x => ?_,?_,?_⟩
  · have := he x
    unfold T P23S3.cost
    positivity
  · intro x R
    have hr : R.val.card + 1 = m := R.property
    have hp : a.p = (m.factorial:ℝ)*d/(n:ℝ)^m := by
      change (m.factorial:ℝ)*a.q/(n:ℝ)^m = _
      rw [show a.q = d from small.symm]
    have b := P23S3.trace_G x R.val hn (by exact_mod_cast hd : (0:ℝ) < d)
      (show Squares.N n d = (n:ℝ)*d from rfl) hp (density_le_one a)
      (he x) (hg x _ hr)
    rw [show R.val.card = m-1 by omega] at b
    exact (le_abs_self _).trans b
  · let c := (((4*(m+1)).choose 2 + 4*(m+1)*(m-1) : ℕ) : ℝ) / ((n:ℝ)*a.p^4)
    have b := starAvg_bound (s := a) hs T E ((a.p^4)⁻¹*16) c
      (fun x => by unfold T P23S3.cost c; exact le_of_eq (by ring))
    change starAvg (s := a) f hs E ≤ e at hm
    refine b.trans ?_
    change _ ≤ (a.p^4)⁻¹ * (16 * e) + c
    rw [← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl
end
end RHM.Parts.P26S5
