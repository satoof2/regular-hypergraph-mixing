import RHM.Parts.P23S2.Core
import RHM.Parts.P23S1

namespace RHM.Parts.P23S2
open Finset RHM.P12S1 RHM.Seats
noncomputable section

/-- Four coordinates as four nested summation indices. -/
def cycleEquiv (S : Type*) : (Fin 4 → S) ≃ S × S × S × S where
  toFun s := (s 0, s 1, s 2, s 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a,b,c,d⟩; rfl

def cycleValue {S : Type*} (U : Matrix S S ℝ) (s : Fin 4 → S) : ℝ :=
  U (s 0) (s 1) * U (s 1) (s 2) * U (s 2) (s 3) * U (s 3) (s 0)

theorem traceFour_eq_cycleSum {S : Type*} [Fintype S] (U : Matrix S S ℝ) :
    RHM.MatrixBounds.traceFour U = ∑ s, cycleValue U s := by
  rw [← Equiv.sum_comp (cycleEquiv S).symm]
  simp [RHM.MatrixBounds.traceFour, Fintype.sum_prod_type, cycleValue, cycleEquiv]

/-- The factorial multiplicity now applies to the actual labeled seats. -/
theorem labeled_trace_ordered {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) :
    (∑ t : OrderedResidualCycle r (P23S1.residual z), cycleValue U t.1) =
      (Nat.factorial (r - 1) : ℝ) ^ 4 * RHM.MatrixBounds.traceFour U := by
  rw [traceFour_eq_cycleSum]
  exact sum_orderedResidualCycle r (P23S1.residual z)
    (P23S1.labeled_seating z).card_Q (cycleValue U)

/-- No nonzero denominator hypothesis is needed: every factorial is positive. -/
theorem labeled_trace_eq_ordered_div {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) :
    RHM.MatrixBounds.traceFour U =
      (∑ t : OrderedResidualCycle r (P23S1.residual z), cycleValue U t.1) /
        (Nat.factorial (r - 1) : ℝ) ^ 4 := by
  rw [labeled_trace_ordered]
  have h : (Nat.factorial (r - 1) : ℝ) ^ 4 ≠ 0 := by positivity
  field_simp

/-- Actual occupancy components are bounded by one, including collisions. -/
theorem abs_fFactor_le_one {p x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : |fFactor p x y| ≤ 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    unfold fFactor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (1-p), mul_nonneg hp (sub_nonneg.mpr hp1)]

theorem abs_gFactor_le_one {p x : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : x = 0 ∨ x = 1) : |x - p| ≤ 1 := by
  rcases hx with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_Fmat_le_one {V S : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (β : S → V) (Q : S → Finset V) (i j : S) :
    |P23S1.Fmat E p β Q i j| ≤ 1 :=
  abs_fFactor_le_one hp hp1 (P23S1.ind_cases _ _ _) (P23S1.ind_cases _ _ _)

theorem abs_Gmat_le_one {V S : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (β : S → V) (R : Finset V) (i j : S) :
    |P23S1.Gmat E p β R i j| ≤ 1 :=
  abs_gFactor_le_one hp hp1 (P23S1.ind2_cases _ _ _ _)

/-- A selected vertex (`none`) followed by an ordering of its residual vertices. -/
def orderedVertices {n r d k : ℕ} (z : SimpleArr n d k r)
    (t : OrderedResidualCycle r (P23S1.residual z)) :
    (Fin 4 × Option (Fin (r - 1))) → Fin n
  | (i, none) => label z (t.1 i)
  | (i, some j) => (t.2 i j).val

/-- Simplicity makes the ordered vertex representation unique. -/
theorem orderedVertices_injective {n r d k : ℕ} (z : SimpleArr n d k r) :
    Function.Injective (orderedVertices z) := by
  rintro ⟨s,e⟩ ⟨u,f⟩ h
  have hv : ∀ i, label z (s i) = label z (u i) :=
    fun i => congrFun h (i, none)
  have he : ∀ i j, (e i j).val = (f i j).val :=
    fun i j => congrFun h (i, some j)
  have hs : s = u := by
    funext i
    apply (P23S1.labeled_seating z).inj _ _ (hv i)
    ext v
    constructor
    · intro hm
      obtain ⟨j,hj⟩ := (e i).surjective ⟨v,hm⟩
      have hh : (f i j).val = v := (he i j).symm.trans (congrArg Subtype.val hj)
      exact hh ▸ (f i j).property
    · intro hm
      obtain ⟨j,hj⟩ := (f i).surjective ⟨v,hm⟩
      have hh : (e i j).val = v := (he i j).trans (congrArg Subtype.val hj)
      exact hh ▸ (e i j).property
  subst u
  have hef : e = f := by
    funext i
    apply Equiv.ext
    intro j
    exact Subtype.ext (he i j)
  subst f
  rfl

/-- The coordinate type has exactly 4r vertices (for r≥1). -/
theorem card_orderedCoordinates (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (Fin 4 × Option (Fin (r - 1))) = 4 * r := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  congr 1
  omega


/-- Extend the cycle weight by zero to all ordered vertex tuples. Injectivity
of `orderedVertices` ensures at most one summand is nonzero. -/
def tupleTraceWeight {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ)
    (x : (Fin 4 × Option (Fin (r - 1))) → Fin n) : ℝ :=
  ∑ t : OrderedResidualCycle r (P23S1.residual z),
    if orderedVertices z t = x then cycleValue U t.1 else 0

theorem sum_tupleTraceWeight {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) :
    (∑ x, tupleTraceWeight z U x) =
      (Nat.factorial (r - 1) : ℝ) ^ 4 * RHM.MatrixBounds.traceFour U := by
  unfold tupleTraceWeight
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact labeled_trace_ordered z U

theorem abs_cycleValue_le_one {S : Type*} (U : Matrix S S ℝ)
    (hU : ∀ i j, |U i j| ≤ 1) (s : Fin 4 → S) : |cycleValue U s| ≤ 1 := by
  unfold cycleValue
  simp only [abs_mul]
  have hm {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 :=
    (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h01 := hm (hU (s 0) (s 1)) (hU (s 1) (s 2))
  have h012 := hm (show |U (s 0) (s 1) * U (s 1) (s 2)| ≤ 1 by rwa [abs_mul])
    (hU (s 2) (s 3))
  simpa only [abs_mul] using hm
    (show |U (s 0) (s 1) * U (s 1) (s 2) * U (s 2) (s 3)| ≤ 1 by
      simpa only [abs_mul] using h012) (hU (s 3) (s 0))

theorem abs_tupleTraceWeight_le_one {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) (hU : ∀ i j, |U i j| ≤ 1)
    (x : (Fin 4 × Option (Fin (r - 1))) → Fin n) :
    |tupleTraceWeight z U x| ≤ 1 := by
  classical
  by_cases hx : ∃ t, orderedVertices z t = x
  · obtain ⟨t,ht⟩ := hx
    have he : tupleTraceWeight z U x = cycleValue U t.1 := by
      unfold tupleTraceWeight
      rw [sum_eq_single t]
      · simp [ht]
      · intro b _ hbt
        have hb : orderedVertices z b ≠ x := by
          intro hb
          exact hbt (orderedVertices_injective z (hb.trans ht.symm))
        simp [hb]
      · simp
    rw [he]
    exact abs_cycleValue_le_one U hU t.1
  · have hz : tupleTraceWeight z U x = 0 := by
      apply sum_eq_zero
      intro t _
      exact if_neg (fun ht => hx ⟨t,ht⟩)
    rw [hz]
    norm_num

/-- Exact injective/collision decomposition of the actual seat trace. -/
theorem labeled_trace_decomposition {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) (roots : Finset (Fin n)) :
    RHM.MatrixBounds.traceFour U =
      ((∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x) +
       ∑ x ∈ univ.filter (fun x => ¬ Good roots x), tupleTraceWeight z U x) /
        (Nat.factorial (r - 1) : ℝ) ^ 4 := by
  rw [← sum_eq_good_add_bad, sum_tupleTraceWeight]
  have h : (Nat.factorial (r - 1) : ℝ) ^ 4 ≠ 0 := by positivity
  field_simp

/-- Existing collision counting applies to the actual seat trace weight. -/
theorem labeled_trace_collision_bound {n r d k : ℕ} (hr : 1 ≤ r)
    (z : SimpleArr n d k r) (U : Matrix (Seat k r) (Seat k r) ℝ)
    (hU : ∀ i j, |U i j| ≤ 1) (roots : Finset (Fin n)) :
    |∑ x ∈ univ.filter (fun x => ¬ Good roots x), tupleTraceWeight z U x| ≤
      (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ) * (n : ℝ)^(4*r-1) := by
  have h := abs_sum_bad_le roots (tupleTraceWeight z U)
    (by norm_num : (0 : ℝ) ≤ 1) (abs_tupleTraceWeight_le_one z U hU)
  simpa only [card_orderedCoordinates r hr, Fintype.card_fin, mul_one] using h


/-- Finite interior trace estimate on the actual labeled seats. Only the
injective pattern estimate is left as input; collisions and multiplicity are
not assumptions. -/
theorem labeled_trace_interior_bound {n r d k : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (z : SimpleArr n d k r) (U : Matrix (Seat k r) (Seat k r) ℝ)
    (hU : ∀ i j, |U i j| ≤ 1) (roots : Finset (Fin n))
    {q N p E : ℝ} (hq : 0 < q) (hN : N = n*q)
    (hp : p = (Nat.factorial (r-1) : ℝ)*q/(n : ℝ)^(r-1)) (hE : 0 ≤ E)
    (hgood : |∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x| ≤
      ((n-roots.card).descFactorial (4*r) : ℝ)*E) :
    |RHM.MatrixBounds.traceFour U / N^4| ≤ (p^4)⁻¹*E +
      (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)/((n : ℝ)*p^4) := by
  let D : ℝ := (Nat.factorial (r-1) : ℝ)^4*N^4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsum : |∑ x, tupleTraceWeight z U x| ≤
      ((n-roots.card).descFactorial (4*r) : ℝ)*E +
      (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)*(n : ℝ)^(4*r-1) := by
    rw [sum_eq_good_add_bad roots]
    exact (abs_add_le _ _).trans
      (add_le_add hgood (labeled_trace_collision_bound hr z U hU roots))
  have hb := div_le_div_of_nonneg_right hsum hD
  have habs : |(∑ x, tupleTraceWeight z U x)/D| =
      |∑ x, tupleTraceWeight z U x|/D := by rw [abs_div, abs_of_nonneg hD]
  rw [← habs] at hb
  have hfact : (Nat.factorial (r-1) : ℝ)^4 ≠ 0 := by positivity
  have heq : (∑ x, tupleTraceWeight z U x)/D = RHM.MatrixBounds.traceFour U/N^4 := by
    rw [sum_tupleTraceWeight]
    exact mul_div_mul_left _ _ hfact
  rw [heq] at hb
  change |RHM.MatrixBounds.traceFour U/N^4| ≤ _ at hb
  dsimp [D] at hb
  rw [add_div, mul_div_right_comm,
    collision_normalized r hr (by positivity) hq.ne' hN hp] at hb
  have hc := (injective_coeff_bound r n hr hn roots hq hN hp).1
  have hc' : ((n-roots.card).descFactorial (4*r) : ℝ) /
      ((Nat.factorial (r-1) : ℝ)^4*N^4) ≤ (p^4)⁻¹ := by linarith
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc' hE) _)


/-- Restricting the vertex sum to injections is the same as restricting the
ordered cycles by their vertex map. -/
theorem sum_good_tupleTraceWeight {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) (roots : Finset (Fin n)) :
    (∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x) =
      ∑ t : OrderedResidualCycle r (P23S1.residual z),
        if Good roots (orderedVertices z t) then cycleValue U t.1 else 0 := by
  classical
  unfold tupleTraceWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp

/-- The normalized weight for a root-avoiding injective cycle. -/
def injectiveCycleWeight {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (C : ℝ)
    (t : OrderedResidualCycle r (P23S1.residual z)) : ℝ :=
  if Good roots (orderedVertices z t) then C⁻¹ else 0

theorem injective_cycle_average {n r d k : ℕ} (z : SimpleArr n d k r)
    (U : Matrix (Seat k r) (Seat k r) ℝ) (roots : Finset (Fin n)) (C : ℝ) :
    (∑ t, injectiveCycleWeight z roots C t * cycleValue U t.1) =
      (∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x)/C := by
  rw [sum_good_tupleTraceWeight, sum_div]
  apply sum_congr rfl
  intro t _
  unfold injectiveCycleWeight
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]


def cycleNext : Fin 4 → Fin 4 := ![1,2,3,0]

theorem cycleValue_eq_prod {S : Type*} (U : Matrix S S ℝ) (s : Fin 4 → S) :
    cycleValue U s = ∏ i, U (s i) (s (cycleNext i)) := by
  simp [cycleValue, cycleNext, Fin.prod_univ_succ]
  ring

def cycleCrossForward {n r d k : ℕ} (z : SimpleArr n d k r)
    (t : OrderedResidualCycle r (P23S1.residual z)) (i : Fin 4) : ℝ :=
  P23S1.ind (P23S1.stateEdges (family z.val z.property))
    (P23S1.residual z (t.1 i)) (label z (t.1 (cycleNext i)))

def cycleCrossBackward {n r d k : ℕ} (z : SimpleArr n d k r)
    (t : OrderedResidualCycle r (P23S1.residual z)) (i : Fin 4) : ℝ :=
  P23S1.ind (P23S1.stateEdges (family z.val z.property))
    (P23S1.residual z (t.1 (cycleNext i))) (label z (t.1 i))

def cycleRootTest {n r d k : ℕ} (z : SimpleArr n d k r) (R : Finset (Fin n))
    (t : OrderedResidualCycle r (P23S1.residual z)) (i : Fin 4) : ℝ :=
  P23S1.ind2 (P23S1.stateEdges (family z.val z.property)) R
    (label z (t.1 i)) (label z (t.1 (cycleNext i)))

/-- Actual F injective average, with the 256 pattern deviations from 21 as input. -/
theorem labeled_F_injective_average {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (C ε : ℝ)
    (hε : ∀ a : Fin 4 → Fin 4,
      |(∑ t, injectiveCycleWeight z roots C t *
        ∏ i, fChoiceMonomial (cycleCrossForward z t i) (cycleCrossBackward z t i) (a i)) -
        p^4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε) :
    |(∑ x ∈ univ.filter (Good roots), tupleTraceWeight z
      (P23S1.Fmat (P23S1.stateEdges (family z.val z.property)) p (label z) (P23S1.residual z)) x)/C|
      ≤ 256*ε := by
  rw [← injective_cycle_average]
  simp_rw [cycleValue_eq_prod]
  exact f_weighted_average_bound hp hp1 (injectiveCycleWeight z roots C)
    (cycleCrossForward z) (cycleCrossBackward z) ε hε

/-- Actual G injective average; roots are retained in every pattern input. -/
theorem labeled_G_injective_average {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (C ε : ℝ)
    (hε : ∀ a : Fin 4 → Fin 2,
      |(∑ t, injectiveCycleWeight z roots C t *
        ∏ i, gChoiceMonomial (cycleRootTest z roots t i) (a i)) -
        p^4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε) :
    |(∑ x ∈ univ.filter (Good roots), tupleTraceWeight z
      (P23S1.Gmat (P23S1.stateEdges (family z.val z.property)) p (label z) roots) x)/C|
      ≤ 16*ε := by
  rw [← injective_cycle_average]
  simp_rw [cycleValue_eq_prod]
  exact g_weighted_average_bound hp hp1 (injectiveCycleWeight z roots C)
    (cycleRootTest z roots) ε hε


/-- The 21 input for F, at the actual injective normalization. -/
def FPatternBound {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) : Prop :=
  ∀ a : Fin 4 → Fin 4,
    |(∑ t, injectiveCycleWeight z roots ((n-roots.card).descFactorial (4*r) : ℝ) t *
      ∏ i, fChoiceMonomial (cycleCrossForward z t i) (cycleCrossBackward z t i) (a i)) -
      p^4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε

def GPatternBound {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) : Prop :=
  ∀ a : Fin 4 → Fin 2,
    |(∑ t, injectiveCycleWeight z roots ((n-roots.card).descFactorial (4*r) : ℝ) t *
      ∏ i, gChoiceMonomial (cycleRootTest z roots t i) (a i)) -
      p^4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε

/-- Remove the normalization even when there are no injective tuples. -/
theorem good_sum_bound_of_average {n r d k : ℕ} (hr : 1 ≤ r)
    (z : SimpleArr n d k r) (U : Matrix (Seat k r) (Seat k r) ℝ)
    (roots : Finset (Fin n)) (E : ℝ)
    (havg : |(∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x) /
      ((n-roots.card).descFactorial (4*r) : ℝ)| ≤ E) :
    |∑ x ∈ univ.filter (Good roots), tupleTraceWeight z U x| ≤
      ((n-roots.card).descFactorial (4*r) : ℝ)*E := by
  by_cases hC : (n-roots.card).descFactorial (4*r) = 0
  · have hc : (univ.filter (Good (ι := Fin 4 × Option (Fin (r-1))) roots)).card = 0 := by
      rw [card_good, card_orderedCoordinates r hr, Fintype.card_fin, hC]
    rw [card_eq_zero.mp hc, sum_empty, hC]
    simp
  · have hp : 0 < ((n-roots.card).descFactorial (4*r) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC
    rw [abs_div, abs_of_pos hp] at havg
    simpa only [mul_comm] using (div_le_iff₀ hp).mp havg

/-- Conditional F trace bound on labeled configurations. All multiplicity,
centering, and collision estimates are proved; pattern concentration is input. -/
theorem labeled_F_trace_bound {n r d k : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (z : SimpleArr n d k r) (roots : Finset (Fin n))
    {N p ε : ℝ} (hd : 0 < (d : ℝ)) (hN : N = n*(d : ℝ))
    (hpdef : p = (Nat.factorial (r-1) : ℝ)*(d : ℝ)/(n : ℝ)^(r-1))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hpattern : FPatternBound z roots p ε) :
    |RHM.MatrixBounds.traceFour
      (P23S1.Fmat (P23S1.stateEdges (family z.val z.property)) p (label z) (P23S1.residual z)) / N^4|
      ≤ (p^4)⁻¹*(256*ε) +
        (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)/((n : ℝ)*p^4) := by
  apply labeled_trace_interior_bound hr hn z _ (abs_Fmat_le_one _ hp hp1 _ _) roots
    hd hN hpdef (by positivity)
  have havg := labeled_F_injective_average z roots hp hp1 _ ε hpattern
  exact good_sum_bound_of_average hr z _ roots _ havg

/-- Conditional G trace bound. The root set remains a parameter, so a
statewise uniform pattern input can be used before taking any expectation. -/
theorem labeled_G_trace_bound {n r d k : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (z : SimpleArr n d k r) (roots : Finset (Fin n))
    {N p ε : ℝ} (hd : 0 < (d : ℝ)) (hN : N = n*(d : ℝ))
    (hpdef : p = (Nat.factorial (r-1) : ℝ)*(d : ℝ)/(n : ℝ)^(r-1))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hpattern : GPatternBound z roots p ε) :
    |RHM.MatrixBounds.traceFour
      (P23S1.Gmat (P23S1.stateEdges (family z.val z.property)) p (label z) roots) / N^4|
      ≤ (p^4)⁻¹*(16*ε) +
        (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)/((n : ℝ)*p^4) := by
  apply labeled_trace_interior_bound hr hn z _ (abs_Gmat_le_one _ hp hp1 _ _) roots
    hd hN hpdef (by positivity)
  have havg := labeled_G_injective_average z roots hp hp1 _ ε hpattern
  exact good_sum_bound_of_average hr z _ roots _ havg


end
end RHM.Parts.P23S2
