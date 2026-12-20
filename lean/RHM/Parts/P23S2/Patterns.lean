import RHM.Parts.P23S2.Seats

namespace RHM.Parts.P23S2
open Finset RHM.P12S1 RHM.Seats
noncomputable section

abbrev VertexTuple (r n : ℕ) := (Fin 4 × Option (Fin (r-1))) → Fin n

def tupleResidual {r n : ℕ} (x : VertexTuple r n) (i : Fin 4) : Finset (Fin n) :=
  univ.image (fun j : Fin (r-1) => x (i, some j))

def tupleInput {r n : ℕ} (x : VertexTuple r n) (i : Fin 4) : Finset (Fin n) :=
  insert (x (i, none)) (tupleResidual x i)

def ValidInputs {n r d k : ℕ} (z : SimpleArr n d k r) (x : VertexTuple r n) : Prop :=
  ∀ i, Function.Injective (fun j : Fin (r-1) => x (i, some j)) ∧
    x (i, none) ∉ tupleResidual x i ∧
    tupleInput x i ∈ P23S1.stateEdges (family z.val z.property)

instance {n r d k : ℕ} (z : SimpleArr n d k r) : DecidablePred (ValidInputs z) := by
  unfold ValidInputs
  infer_instance

/-- Every incidence of an actual input edge is an actual labeled seat. -/
theorem exists_labeled_seat {n r d k : ℕ} (z : SimpleArr n d k r)
    {A : Finset (Fin n)} {v : Fin n}
    (hA : A ∈ P23S1.stateEdges (family z.val z.property)) (hv : v ∈ A) :
    ∃ s : Seat k r, label z s = v ∧ P23S1.residual z s = A.erase v := by
  obtain ⟨e,he,heA⟩ := mem_map.mp hA
  obtain ⟨b,hb⟩ := mem_family_iff.mp he
  have hblock : blockVerts z.val b = A := by
    rw [← heA]
    exact congrArg Subtype.val hb
  obtain ⟨i,hi⟩ := mem_blockVerts_iff.mp (hblock ▸ hv)
  refine ⟨(b,i),hi,?_⟩
  change (blockVerts z.val b).erase (label z (b,i)) = A.erase v
  change label z (b,i) = v at hi
  rw [hblock,hi]

theorem tupleResidual_orderedVertices {n r d k : ℕ} (z : SimpleArr n d k r)
    (t : OrderedResidualCycle r (P23S1.residual z)) (i : Fin 4) :
    tupleResidual (orderedVertices z t) i = P23S1.residual z (t.1 i) := by
  ext v
  simp only [tupleResidual, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact (t.2 i j).property
  · intro hv
    obtain ⟨j,hj⟩ := (t.2 i).surjective ⟨v,hv⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem validInputs_orderedVertices {n r d k : ℕ} (z : SimpleArr n d k r)
    (t : OrderedResidualCycle r (P23S1.residual z)) : ValidInputs z (orderedVertices z t) := by
  intro i
  refine ⟨?_,?_,?_⟩
  · intro a b h
    exact (t.2 i).injective (Subtype.ext h)
  · rw [tupleResidual_orderedVertices]
    exact (P23S1.labeled_seating z).input (t.1 i) |>.1
  · unfold tupleInput
    rw [tupleResidual_orderedVertices]
    exact (P23S1.labeled_seating z).input (t.1 i) |>.2

/-- The support of ordered cycles is precisely the four valid input edges. -/
theorem exists_orderedVertices_iff {n r d k : ℕ} (z : SimpleArr n d k r)
    (x : VertexTuple r n) :
    (∃ t, orderedVertices z t = x) ↔ ValidInputs z x := by
  classical
  constructor
  · rintro ⟨t,rfl⟩
    exact validInputs_orderedVertices z t
  · intro hx
    have hs : ∀ i, ∃ s : Seat k r,
        label z s = x (i,none) ∧ P23S1.residual z s = tupleResidual x i := by
      intro i
      obtain ⟨s,hv,hR⟩ := exists_labeled_seat z (hx i).2.2
        (mem_insert_self _ _)
      refine ⟨s,hv,?_⟩
      rw [hR,tupleInput,erase_insert (hx i).2.1]
    choose s hv hR using hs
    let e (i : Fin 4) : Fin (r-1) ≃ P23S1.residual z (s i) :=
      Equiv.ofBijective (fun j => ⟨x (i,some j), by
        rw [hR i]; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩) (by
          constructor
          · intro a b h
            exact (hx i).1 (congrArg Subtype.val h)
          · intro v
            have hm : v.val ∈ tupleResidual x i := by simpa only [hR i] using v.property
            obtain ⟨j,_,hj⟩ := mem_image.mp hm
            exact ⟨j,Subtype.ext hj⟩)
    refine ⟨⟨s,e⟩,?_⟩
    funext a
    rcases a with ⟨i,j⟩
    cases j with
    | none => exact hv i
    | some j => rfl

/-- On injective tuples, validity consists only of the four presence tests. -/
theorem validInputs_of_injective {n r d k : ℕ} (z : SimpleArr n d k r)
    (x : VertexTuple r n) (hx : Function.Injective x) :
    ValidInputs z x ↔ ∀ i, tupleInput x i ∈ P23S1.stateEdges (family z.val z.property) := by
  constructor
  · intro h i; exact (h i).2.2
  · intro h i
    refine ⟨?_,?_,h i⟩
    · intro a b hab
      have := hx hab
      simpa using this
    · intro hm
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      have := hx hj
      cases this

/-- All directed residual/selected-vertex edges, including the four inputs. -/
def tupleCross {r n : ℕ} (x : VertexTuple r n) (i j : Fin 4) : Finset (Fin n) :=
  insert (x (j,none)) (tupleResidual x i)

theorem tupleCross_injective {r n : ℕ} (hr : 2 ≤ r) (x : VertexTuple r n)
    (hx : Function.Injective x) : Function.Injective (fun ij : Fin 4 × Fin 4 => tupleCross x ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  change tupleCross x i j = tupleCross x a b at h
  have hb : x (j,none) ∈ tupleCross x a b := h ▸ mem_insert_self _ _
  have hj : j = b := by
    rcases mem_insert.mp hb with he | hm
    · exact congrArg Prod.fst (hx he)
    · obtain ⟨l,_,hl⟩ := mem_image.mp hm
      have := hx hl
      cases this
  let l : Fin (r-1) := ⟨0,by omega⟩
  have hm : x (i,some l) ∈ tupleCross x i j :=
    mem_insert_of_mem (mem_image.mpr ⟨l,mem_univ _,rfl⟩)
  rw [h] at hm
  have hi : i = a := by
    rcases mem_insert.mp hm with he | hm
    · have := hx he
      cases this
    · obtain ⟨m,_,hm⟩ := mem_image.mp hm
      exact (congrArg Prod.fst (hx hm)).symm
  exact Prod.ext hi hj

/-- Input, forward crossing, backward crossing: twelve different directed pairs. -/
def fEdgePair (a : Fin 4 × Fin 3) : Fin 4 × Fin 4 :=
  if a.2 = 0 then (a.1,a.1) else if a.2 = 1 then (a.1,cycleNext a.1)
    else (cycleNext a.1,a.1)

theorem fEdgePair_injective : Function.Injective fEdgePair := by decide

theorem f_edges_distinct {r n : ℕ} (hr : 2 ≤ r) (x : VertexTuple r n)
    (hx : Function.Injective x) :
    Function.Injective (fun a : Fin 4 × Fin 3 =>
      tupleCross x (fEdgePair a).1 (fEdgePair a).2) :=
  (tupleCross_injective hr x hx).comp fEdgePair_injective

/-- Every F edge has a free vertex outside the roots. -/
theorem f_edge_has_free_vertex {r n : ℕ} (x : VertexTuple r n) (roots : Finset (Fin n))
    (hx : Good roots x) (a : Fin 4 × Fin 3) :
    ∃ v ∈ tupleCross x (fEdgePair a).1 (fEdgePair a).2, v ∉ roots :=
  ⟨x ((fEdgePair a).2,none),mem_insert_self _ _,hx.2 _⟩


def tupleRootEdge {r n : ℕ} (x : VertexTuple r n) (roots : Finset (Fin n))
    (i : Fin 4) : Finset (Fin n) := insert (x (i,none)) (insert (x (cycleNext i,none)) roots)

theorem cycle_pair_injective : Function.Injective (fun i : Fin 4 => ({i,cycleNext i} : Finset (Fin 4))) := by decide

theorem selected_mem_tupleRootEdge {r n : ℕ} (x : VertexTuple r n)
    (roots : Finset (Fin n)) (hx : Good roots x) (a i : Fin 4) :
    x (a,none) ∈ tupleRootEdge x roots i ↔ a = i ∨ a = cycleNext i := by
  simp [tupleRootEdge, hx.2 (a,none), hx.1.eq_iff]

theorem tupleRootEdge_injective {r n : ℕ} (x : VertexTuple r n)
    (roots : Finset (Fin n)) (hx : Good roots x) : Function.Injective (tupleRootEdge x roots) := by
  intro i j hij
  apply cycle_pair_injective
  ext a
  have hm : x (a,none) ∈ tupleRootEdge x roots i ↔ x (a,none) ∈ tupleRootEdge x roots j := by rw [hij]
  simpa only [selected_mem_tupleRootEdge x roots hx, mem_insert, mem_singleton] using hm

theorem input_ne_rootEdge {r n : ℕ} (hr : 2 ≤ r) (x : VertexTuple r n)
    (roots : Finset (Fin n)) (hx : Good roots x) (i j : Fin 4) :
    tupleInput x i ≠ tupleRootEdge x roots j := by
  intro he
  let l : Fin (r-1) := ⟨0,by omega⟩
  have hm : x (i,some l) ∈ tupleInput x i :=
    mem_insert_of_mem (mem_image.mpr ⟨l,mem_univ _,rfl⟩)
  rw [he] at hm
  rcases mem_insert.mp hm with h | hm
  · have := hx.1 h
    cases this
  · rcases mem_insert.mp hm with h | hm
    · have := hx.1 h
      cases this
    · exact hx.2 _ hm

/-- Four input edges and four rooted test edges form a simple pattern. -/
def gEdge {r n : ℕ} (x : VertexTuple r n) (roots : Finset (Fin n)) :
    Sum (Fin 4) (Fin 4) → Finset (Fin n) :=
  Sum.elim (tupleInput x) (tupleRootEdge x roots)

theorem g_edges_distinct {r n : ℕ} (hr : 2 ≤ r) (x : VertexTuple r n)
    (roots : Finset (Fin n)) (hx : Good roots x) : Function.Injective (gEdge x roots) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have he : tupleCross x i i = tupleCross x j j := h
      have hij := tupleCross_injective hr x hx.1 (a₁ := (i,i)) (a₂ := (j,j)) he
      exact congrArg Sum.inl (congrArg Prod.fst hij)
    | inr j => exact False.elim (input_ne_rootEdge hr x roots hx i j h)
  | inr i =>
    cases b with
    | inl j => exact False.elim (input_ne_rootEdge hr x roots hx j i h.symm)
    | inr j => exact congrArg Sum.inr (tupleRootEdge_injective x roots hx h)

theorem g_edge_has_free_vertex {r n : ℕ} (x : VertexTuple r n) (roots : Finset (Fin n))
    (hx : Good roots x) (a : Sum (Fin 4) (Fin 4)) :
    ∃ v ∈ gEdge x roots a, v ∉ roots := by
  cases a with
  | inl i => exact ⟨x (i,none),mem_insert_self _ _,hx.2 _⟩
  | inr i => exact ⟨x (i,none),mem_insert_self _ _,hx.2 _⟩


/-- Exact change of variables from seat enumerations to valid vertex tuples. -/
theorem sum_orderedVertices {n r d k : ℕ} (z : SimpleArr n d k r)
    (f : VertexTuple r n → ℝ) :
    (∑ t : OrderedResidualCycle r (P23S1.residual z), f (orderedVertices z t)) =
      ∑ x ∈ univ.filter (ValidInputs z), f x := by
  classical
  apply sum_bij (fun t _ => orderedVertices z t)
  · intro t _
    simp only [mem_filter, mem_univ, true_and]
    exact validInputs_orderedVertices z t
  · intro a _ b _ h
    exact orderedVertices_injective z h
  · intro x hx
    obtain ⟨t,ht⟩ := (exists_orderedVertices_iff z x).mpr (mem_filter.mp hx).2
    exact ⟨t,mem_univ _,ht⟩
  · intro t _; rfl

def tupleCrossForward {n r d k : ℕ} (z : SimpleArr n d k r) (x : VertexTuple r n) (i : Fin 4) : ℝ :=
  P23S1.ind (P23S1.stateEdges (family z.val z.property)) (tupleResidual x i) (x (cycleNext i,none))

def tupleCrossBackward {n r d k : ℕ} (z : SimpleArr n d k r) (x : VertexTuple r n) (i : Fin 4) : ℝ :=
  P23S1.ind (P23S1.stateEdges (family z.val z.property)) (tupleResidual x (cycleNext i)) (x (i,none))

def tupleRootTest {n r d k : ℕ} (z : SimpleArr n d k r) (roots : Finset (Fin n))
    (x : VertexTuple r n) (i : Fin 4) : ℝ :=
  P23S1.ind2 (P23S1.stateEdges (family z.val z.property)) roots (x (i,none)) (x (cycleNext i,none))

/-- Pattern average over all root-avoiding injections, with four mandatory inputs. -/
def tuplePatternAverage {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (C : ℝ) (f : VertexTuple r n → ℝ) : ℝ :=
  (∑ x ∈ univ.filter (Good roots),
    if ∀ i, tupleInput x i ∈ P23S1.stateEdges (family z.val z.property) then f x else 0)/C

theorem tuplePatternAverage_eq {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (C : ℝ) (f : VertexTuple r n → ℝ) :
    tuplePatternAverage z roots C f =
      ∑ t, injectiveCycleWeight z roots C t * f (orderedVertices z t) := by
  classical
  have he : (∑ t, injectiveCycleWeight z roots C t * f (orderedVertices z t)) =
      ∑ x ∈ univ.filter (ValidInputs z), if Good roots x then C⁻¹*f x else 0 := by
    simpa only [injectiveCycleWeight, ite_mul, zero_mul] using
      sum_orderedVertices z (fun x => if Good roots x then C⁻¹*f x else 0)
  rw [he]
  unfold tuplePatternAverage
  rw [sum_div]
  simp only [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hg : Good roots x
  · have hv := validInputs_of_injective z x hg.1
    simp [hg,hv,div_eq_mul_inv,mul_comm]
  · simp [hg]

/-- Vertex-tuple form of the 256 concentration inputs. -/
def TupleFPatternBound {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) : Prop :=
  ∀ a : Fin 4 → Fin 4,
    |tuplePatternAverage z roots ((n-roots.card).descFactorial (4*r))
      (fun x => ∏ i, fChoiceMonomial (tupleCrossForward z x i) (tupleCrossBackward z x i) (a i)) -
      p^4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε

def TupleGPatternBound {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) : Prop :=
  ∀ a : Fin 4 → Fin 2,
    |tuplePatternAverage z roots ((n-roots.card).descFactorial (4*r))
      (fun x => ∏ i, gChoiceMonomial (tupleRootTest z roots x i) (a i)) -
      p^4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε

theorem tupleFPatternBound_iff {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) :
    TupleFPatternBound z roots p ε ↔ FPatternBound z roots p ε := by
  unfold TupleFPatternBound FPatternBound
  simp only [tuplePatternAverage_eq, tupleCrossForward, tupleCrossBackward,
    tupleResidual_orderedVertices, orderedVertices, cycleCrossForward, cycleCrossBackward]

theorem tupleGPatternBound_iff {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (p ε : ℝ) :
    TupleGPatternBound z roots p ε ↔ GPatternBound z roots p ε := by
  unfold TupleGPatternBound GPatternBound
  simp only [tuplePatternAverage_eq, tupleRootTest, orderedVertices, cycleRootTest]


theorem tupleCross_card {r n : ℕ} (hr : 1 ≤ r) (x : VertexTuple r n)
    (hx : Function.Injective x) (i j : Fin 4) : (tupleCross x i j).card = r := by
  have hn : x (j,none) ∉ tupleResidual x i := by
    intro hm
    obtain ⟨a,_,ha⟩ := mem_image.mp hm
    have := hx ha
    cases this
  rw [tupleCross, card_insert_of_not_mem hn, tupleResidual,
    card_image_of_injective _ (show Function.Injective (fun a : Fin (r-1) => x (i,some a)) from
      fun a b h => by simpa using hx h), card_univ, Fintype.card_fin]
  omega

theorem cycleNext_ne (i : Fin 4) : i ≠ cycleNext i := by fin_cases i <;> decide

theorem tupleRootEdge_card {r n : ℕ} (x : VertexTuple r n) (roots : Finset (Fin n))
    (hx : Good roots x) (hroots : roots.card + 2 = r) (i : Fin 4) :
    (tupleRootEdge x roots i).card = r := by
  have hn : x (i,none) ∉ insert (x (cycleNext i,none)) roots := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => cycleNext_ne i (congrArg Prod.fst (hx.1 h)),hx.2 _⟩
  rw [tupleRootEdge,card_insert_of_not_mem hn,card_insert_of_not_mem (hx.2 _)]
  omega

/-- The mandatory input condition is literally the product of four input indicators. -/
theorem tuplePatternAverage_inputs {n r d k : ℕ} (z : SimpleArr n d k r)
    (roots : Finset (Fin n)) (C : ℝ) (f : VertexTuple r n → ℝ) :
    tuplePatternAverage z roots C f =
      (∑ x ∈ univ.filter (Good roots),
        (∏ i : Fin 4, if tupleInput x i ∈ P23S1.stateEdges (family z.val z.property)
          then (1 : ℝ) else 0) * f x)/C := by
  unfold tuplePatternAverage
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_boole]
  split_ifs <;> simp

/-- Ready-to-use F estimate with 21 supplied in vertex-tuple coordinates. -/
theorem F_trace_of_tuple_patterns {n r d k : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (z : SimpleArr n d k r) (roots : Finset (Fin n))
    {N p ε : ℝ} (hd : 0 < (d : ℝ)) (hN : N = n*(d : ℝ))
    (hpdef : p = (Nat.factorial (r-1) : ℝ)*(d : ℝ)/(n : ℝ)^(r-1))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hpattern : TupleFPatternBound z roots p ε) :
    |RHM.MatrixBounds.traceFour
      (P23S1.Fmat (P23S1.stateEdges (family z.val z.property)) p (label z) (P23S1.residual z)) / N^4|
      ≤ (p^4)⁻¹*(256*ε) +
        (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)/((n : ℝ)*p^4) :=
  labeled_F_trace_bound hr hn z roots hd hN hpdef hp hp1 hε
    ((tupleFPatternBound_iff z roots p ε).mp hpattern)

theorem G_trace_of_tuple_patterns {n r d k : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (z : SimpleArr n d k r) (roots : Finset (Fin n))
    {N p ε : ℝ} (hd : 0 < (d : ℝ)) (hN : N = n*(d : ℝ))
    (hpdef : p = (Nat.factorial (r-1) : ℝ)*(d : ℝ)/(n : ℝ)^(r-1))
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hpattern : TupleGPatternBound z roots p ε) :
    |RHM.MatrixBounds.traceFour
      (P23S1.Gmat (P23S1.stateEdges (family z.val z.property)) p (label z) roots) / N^4|
      ≤ (p^4)⁻¹*(16*ε) +
        (((4*r).choose 2 + 4*r*roots.card : ℕ) : ℝ)/((n : ℝ)*p^4) :=
  labeled_G_trace_bound hr hn z roots hd hN hpdef hp hp1 hε
    ((tupleGPatternBound_iff z roots p ε).mp hpattern)


end
end RHM.Parts.P23S2
