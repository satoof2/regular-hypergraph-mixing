import RHM.Main
import RHM.GapLower
import RHM.Parts.P26S5

/-! RHM-26-6: independent seat/shared controls on the reduced family supply
`Main.Estimates`. Concentration inputs remain explicit; the elementary remainder,
parameter reduction, and uniform threshold bookkeeping are proved here. -/
namespace RHM.Parts.P26S6
open Pairs Seats Squares Filter
open scoped Topology
noncomputable section

@[simp] theorem reduced_q (s : Parameters) : (reduced s).q = s.q := by
  change min s.q (s.D-s.q) = s.q
  exact min_eq_left (by unfold Parameters.q; omega)

@[simp] theorem reduced_p (s : Parameters) : (reduced s).p = s.p := by
  simp only [Parameters.p, reduced_q]
  rfl

theorem reduced_small (s : Parameters) : (reduced s).d = (reduced s).q := by
  rw [reduced_q]; rfl

theorem reduced_N_pos (s : Parameters) (hs : Feasible s) :
    0 < Squares.N (reduced s).n (reduced s).d := by
  have hn : 0 < s.n := by have := (sizes s hs).1; omega
  have hq := (sizes s hs).2
  change 0 < (s.n : ℝ)*(s.q : ℝ)
  positivity

/-- Exact integer seat count required by the downstream second-moment bridge. -/
theorem reduced_seat_count (s : Parameters) (hs : Feasible s) :
    s.N / s.r * (reduced s).r = (reduced s).n * (reduced s).d := by
  have hf := reduced_feasible s hs
  obtain ⟨z,_,_⟩ := hf.two_states
  have e := state_edge_count z (by have := hf.uniformity; omega)
  change z.val.card = s.N / s.r at e
  rw [← e]
  exact state_edge_count_mul z

/-- Seat control on every test function in the small-J branch. -/
def SeatBound (s : Parameters) (a : ℝ) : Prop :=
  ∀ (hN : 0 < Squares.N (reduced s).n (reduced s).d)
    (f : State (reduced s).n (reduced s).r (reduced s).d → ℝ)
    (hS : 0 < Seats.S (k := s.N/s.r) f),
    Seats.J (Squares.N (reduced s).n (reduced s).d) f hN hS ≤ 4*((reduced s).r : ℝ)+4 →
    (1-(reduced s).p)^2-a ≤
      2*Seats.Z₀ (k := s.N/s.r) f /
        (Squares.N (reduced s).n (reduced s).d * Seats.S (k := s.N/s.r) f)

/-- Shared control, independently of the seat error. -/
def SharedBound (s : Parameters) (b : ℝ) : Prop :=
  ∀ (hN : 0 < Squares.N (reduced s).n (reduced s).d)
    (f : State (reduced s).n (reduced s).r (reduced s).d → ℝ)
    (hS : 0 < Seats.S (k := s.N/s.r) f),
    Seats.J (Squares.N (reduced s).n (reduced s).d) f hN hS ≤ 4*((reduced s).r : ℝ)+4 →
    -((reduced s).p*Seats.Z₀ (k := s.N/s.r) f) -
      b*(Squares.N (reduced s).n (reduced s).d * Seats.S (k := s.N/s.r) f)/2 ≤
        Seats.M (k := s.N/s.r) f

theorem inputs {s : Parameters} (hs : Feasible s)
    (hn : 3+s.r*s.r+4*s.r ≤ s.n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (seat : SeatBound s a) (shared : SharedBound s b) :
    GapLower.Inputs (reduced s) (s.N/s.r) a b where
  small := reduced_small s
  hr := hs.uniformity
  hq := (sizes s hs).2
  hn := hn
  hN := reduced_N_pos s hs
  hp0 := (P30S3.density (reduced s) (reduced_feasible s hs)).1
  hp := (P30S3.density (reduced s) (reduced_feasible s hs)).2
  ha := ha
  hb := hb
  seat := seat (reduced_N_pos s hs)
  shared := shared (reduced_N_pos s hs)

theorem bound {s : Parameters} (hs : Feasible s)
    (hn : 3+s.r*s.r+4*s.r ≤ s.n) {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (seat : SeatBound s a) (shared : SharedBound s b)
    (budget : a+b+GapLower.remainder (reduced s) ≤ τ) : Main.Bound s τ := by
  have h := GapLower.lower (inputs hs hn ha hb seat shared) budget
  simpa only [Main.Bound,reduced_p] using h

/-- The common size threshold also pays the elementary remainder, uniformly in degree. -/
theorem remainder_uniform (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      3+s.r*s.r+4*s.r ≤ s.n ∧ GapLower.remainder (reduced s) ≤ ε := by
  have lim : Tendsto (fun n : ℕ => (2*(3+(r : ℝ)*r)+8*r)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hε))
  refine ⟨max m (3+r*r+4*r),?_⟩
  intro s hr hs hn
  refine ⟨by rw [hr]; omega,?_⟩
  have h := GapLower.remainder_le (s := reduced s)
    (by have := (sizes s hs).1; change 0 < s.n; omega) (sizes s hs).2
  have he : (2*(3+((reduced s).r : ℝ)*(reduced s).r)+8*(reduced s).r) /
      ((reduced s).n : ℝ) < ε := by
    change (2*(3+(s.r : ℝ)*s.r)+8*s.r)/(s.n : ℝ) < ε
    rw [hr]
    exact hm s.n (by omega)
  exact h.trans he.le

/-- The error is chosen before the test function; early indices need no estimates. -/
def SparseControl (r : ℕ) (test : Parameters → ℝ → Prop) : Prop :=
  ∀ f : AsymptoticFamily r, Tendsto (fun i => (f.params i).p) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ ε ∧ test (f.params i) a

/-- One threshold for all feasible degrees in a fixed interior density range. -/
def InteriorControl (r : ℕ) (test : Parameters → ℝ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n → η ≤ s.p →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ ε ∧ test s a

structure Control (r : ℕ) (test : Parameters → ℝ → Prop) : Prop where
  sparse : SparseControl r test
  interior : InteriorControl r test

/-- The sparse branch needs no interior hypotheses. -/
theorem sparse_bound {r : ℕ} (sparseSeat : SparseControl r SeatBound)
    (sparseShared : SparseControl r SharedBound) :
    ∀ f : AsymptoticFamily r, Tendsto (fun i => (f.params i).p) atTop (𝓝 0) →
      ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop, Main.Bound (f.params i) τ := by
  intro f hp τ hτ
  have ht : 0 < τ/3 := by positivity
  obtain ⟨m,hm⟩ := remainder_uniform r (τ/3) ht
  filter_upwards [sparseSeat f hp (τ/3) ht, sparseShared f hp (τ/3) ht,
    f.grows.eventually_ge_atTop m] with i ha hb hn
  obtain ⟨a,ha,haτ,hseat⟩ := ha
  obtain ⟨b,hb,hbτ,hshared⟩ := hb
  obtain ⟨hsize,hrem⟩ := hm (f.params i) (f.fixed_r i) (f.feasible i) hn
  exact bound (f.feasible i) hsize ha hb hseat hshared
    (GapLower.budget_thirds haτ hbτ hrem)

/-- Sparse seat, interior seat, and shared controls are independent inputs.
The output is exactly the type consumed by ticket 30-5. -/
theorem estimates {r : ℕ} (sparseSeat : SparseControl r SeatBound)
    (interiorSeat : InteriorControl r SeatBound) (shared : Control r SharedBound) :
    Main.Estimates r where
  sparse := sparse_bound sparseSeat shared.sparse
  interior := by
    intro η hη τ hτ
    have ht : 0 < τ/3 := by positivity
    obtain ⟨ma,ha⟩ := interiorSeat η hη (τ/3) ht
    obtain ⟨mb,hb⟩ := shared.interior η hη (τ/3) ht
    obtain ⟨mc,hc⟩ := remainder_uniform r (τ/3) ht
    refine ⟨max ma (max mb mc),?_⟩
    intro s hr hs hn hp
    obtain ⟨a,ha0,haτ,hseat⟩ := ha s hr hs (by omega) hp
    obtain ⟨b,hb0,hbτ,hshared⟩ := hb s hr hs (by omega) hp
    obtain ⟨hsize,hrem⟩ := hc s hr hs (by omega)
    exact bound hs hsize ha0 hb0 hseat hshared (GapLower.budget_thirds haτ hbτ hrem)

theorem estimates_of_controls {r : ℕ} (seat : Control r SeatBound)
    (shared : Control r SharedBound) : Main.Estimates r :=
  estimates seat.sparse seat.interior shared

/-- Convert upstream vanishing envelopes into the sparse control interface. -/
theorem sparse_control_of_envelopes {r : ℕ} {test : Parameters → ℝ → Prop}
    (h : ∀ f : AsymptoticFamily r,
      Tendsto (fun i => (f.params i).p) atTop (𝓝 0) →
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, 0 ≤ a i ∧ test (f.params i) (a i)) : SparseControl r test := by
  intro f hp ε hε
  obtain ⟨a,ha,htest⟩ := h f hp
  filter_upwards [htest,ha.eventually (gt_mem_nhds hε)] with i hi he
  exact ⟨a i,hi.1,he.le,hi.2⟩

/-- Interior envelopes may have a separate validity threshold; it is merged
with the vanishing threshold before quantifying over configurations/functions. -/
theorem interior_control_of_envelopes {r : ℕ} {test : Parameters → ℝ → Prop}
    (h : ∀ η : ℝ, 0 < η → ∃ a : Parameters → ℝ, ∃ m : ℕ,
      (∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n → η ≤ s.p →
        0 ≤ a s ∧ test s (a s)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∀ s : Parameters,
        s.r = r → Feasible s → l ≤ s.n → η ≤ s.p → a s ≤ ε)) :
    InteriorControl r test := by
  intro η hη ε hε
  obtain ⟨a,m,ha,hsmall⟩ := h η hη
  obtain ⟨l,hl⟩ := hsmall ε hε
  refine ⟨max m l,?_⟩
  intro s hr hs hn hp
  obtain ⟨h0,htest⟩ := ha s hr hs (by omega) hp
  exact ⟨a s,h0,hl s hr hs (by omega) hp,htest⟩

/-- Application at the 30-5 interface, without importing Main.Final. -/
theorem uniform_lower {r : ℕ} (sparseSeat : SparseControl r SeatBound)
    (interiorSeat : InteriorControl r SeatBound) (shared : Control r SharedBound)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, ∀ s : Parameters, s.r = r → Feasible s → m ≤ s.n →
      (1-s.p)^3-τ ≤ P30S3.G s :=
  Main.uniform_lower (estimates sparseSeat interiorSeat shared) τ hτ


/-- The now-available sparse seat theorem supplies this field without a new assumption. -/
theorem sparse_seat (r : ℕ) : SparseControl r SeatBound := by
  intro f hp ε hε
  exact P25S5.sparse f hp ε hε

/-- Only the interior seat and the shared controls remain as external inputs. -/
theorem estimates_of_interior_shared {r : ℕ}
    (interiorSeat : InteriorControl r SeatBound) (shared : Control r SharedBound) :
    Main.Estimates r := estimates (sparse_seat r) interiorSeat shared


/-- Ticket 26-5 supplies sparse shared control outright and interior shared
control from its explicit root-uniform trace input. -/
theorem shared_control_of_trace {r : ℕ} (h : P26S5.TraceControl r) :
    Control r SharedBound where
  sparse := by
    intro f hp ε hε
    exact P26S5.sparse f hp ε hε
  interior := by
    intro η hη ε hε
    exact P26S5.interior_control h η hη ε hε

/-- Concrete upstream assembly: only interior seat and root-uniform interior
trace control remain. Both sparse branches are supplied by 25-5 and 26-5. -/
theorem estimates_of_interior_trace {r : ℕ}
    (interiorSeat : InteriorControl r SeatBound) (trace : P26S5.TraceControl r) :
    Main.Estimates r :=
  estimates_of_interior_shared interiorSeat (shared_control_of_trace trace)


/-- Unconditional sparse lower branch, using the now-available upstream theorems. -/
theorem sparse_lower {r : ℕ} (f : AsymptoticFamily r)
    (hp : Tendsto (fun i => (f.params i).p) atTop (𝓝 0))
    (τ : ℝ) (hτ : 0 < τ) : ∀ᶠ i in atTop, Main.Bound (f.params i) τ :=
  sparse_bound (sparse_seat r) (fun F hF ε hε => P26S5.sparse F hF ε hε) f hp τ hτ


end
end RHM.Parts.P26S6
