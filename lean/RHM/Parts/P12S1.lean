import RHM.Basic
import RHM.Parts.P10S1
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-!
# RHM-12-1: the fiber of the arrangement map

`main.tex` L135 (7f61b43): give each vertex `q` tokens and arrange them in `k`
numbered blocks of `r` seats. An arrangement is a bijection from tokens
`Fin n × Fin q` to seats `Fin k × Fin r`; it is simple if every block carries `r`
distinct vertices and different blocks carry different vertex sets. Its family is
then a state with degree `q`.

`fiberEquiv` identifies the arrangements over a fixed family `F` with the triples

* `Fin k ≃ F` (which edge sits in which block),
* `∀ e : F, Fin r ≃ e` (which vertex of the edge sits in which seat),
* `∀ v, Fin q ≃ {e : F // v ∈ e}` (which token of `v` sits in which occurrence of `v`),

and `card_fiber` gives `k! (r!)^k (q!)^n` when `|F| = k`. `sum_family` pushes the
counting sum over simple arrangements to `k! (r!)^k (q!)^n` times the sum over
states, so the uniform law on simple arrangements has the uniform law on states as
its image. Neither the kernel of RHM-10 nor connectivity is used. The relation
`k r = n q` (hence `|F| = k`) comes from `State.r_mul_card` (RHM-10-1).
-/
namespace RHM
namespace P12S1

open Finset Function

variable {n q k r : ℕ}

/-- Tokens: `q` copies of each vertex. -/
abbrev Token (n q : ℕ) := Fin n × Fin q
/-- Seats: `k` numbered blocks of `r` seats. -/
abbrev Seat (k r : ℕ) := Fin k × Fin r
/-- An arrangement of tokens on seats. -/
abbrev Arr (n q k r : ℕ) := Token n q ≃ Seat k r

/-- The vertex in seat `i` of block `b`. -/
def vertexAt (x : Arr n q k r) (b : Fin k) (i : Fin r) : Fin n := (x.symm (b, i)).1

/-- The vertex set of block `b`. -/
def blockVerts (x : Arr n q k r) (b : Fin k) : Finset (Fin n) := univ.image (vertexAt x b)

/-- Simple: distinct vertices within each block, distinct vertex sets across blocks. -/
def IsSimple (x : Arr n q k r) : Prop :=
  (∀ b, Injective (vertexAt x b)) ∧ Injective (blockVerts x)

theorem card_blockVerts {x : Arr n q k r} (hx : IsSimple x) (b : Fin k) :
    (blockVerts x b).card = r := by
  rw [blockVerts, card_image_of_injective _ (hx.1 b), card_univ, Fintype.card_fin]

/-- The edge carried by block `b` of a simple arrangement. -/
def blockEdge (x : Arr n q k r) (hx : IsSimple x) (b : Fin k) : Edge n r :=
  ⟨blockVerts x b, card_blockVerts hx b⟩

theorem blockEdge_injective {x : Arr n q k r} (hx : IsSimple x) :
    Injective (blockEdge x hx) := fun _ _ h => hx.2 (congrArg Subtype.val h)

theorem mem_blockVerts_iff {x : Arr n q k r} {b : Fin k} {v : Fin n} :
    v ∈ blockVerts x b ↔ ∃ i, vertexAt x b i = v := by
  simp [blockVerts]

/-- The block of a token of `v` contains `v`. -/
theorem mem_blockVerts_token (x : Arr n q k r) (v : Fin n) (j : Fin q) :
    v ∈ blockVerts x (x (v, j)).1 :=
  mem_blockVerts_iff.2 ⟨(x (v, j)).2, by simp [vertexAt]⟩

/-- In a simple arrangement, two tokens of `v` in the same block are equal. -/
theorem token_block_injective {x : Arr n q k r} (hx : IsSimple x) (v : Fin n) :
    Injective (fun j : Fin q => (x (v, j)).1) := by
  intro j j' h
  have h1 : vertexAt x (x (v, j)).1 (x (v, j)).2 = v := by simp [vertexAt]
  have h2 : vertexAt x (x (v, j)).1 (x (v, j')).2 = v := by
    simp only at h; rw [h]; simp [vertexAt]
  have h3 : (x (v, j)).2 = (x (v, j')).2 := hx.1 _ (h1.trans h2.symm)
  have h4 : x (v, j) = x (v, j') := Prod.ext h h3
  simpa using x.injective h4

/-- Every block containing `v` holds a token of `v`. -/
theorem exists_token_of_mem {x : Arr n q k r} {b : Fin k} {v : Fin n}
    (h : v ∈ blockVerts x b) : ∃ j, (x (v, j)).1 = b := by
  obtain ⟨i, hi⟩ := mem_blockVerts_iff.1 h
  refine ⟨(x.symm (b, i)).2, ?_⟩
  have : (v, (x.symm (b, i)).2) = x.symm (b, i) := Prod.ext hi.symm rfl
  rw [this]; simp

/-- Each vertex lies in exactly `q` blocks of a simple arrangement. -/
theorem card_blocks_containing {x : Arr n q k r} (hx : IsSimple x) (v : Fin n) :
    (univ.filter (fun b => v ∈ blockVerts x b)).card = q := by
  have h : (univ : Finset (Fin q)).card = (univ.filter (fun b => v ∈ blockVerts x b)).card := by
    refine card_bij (fun j _ => (x (v, j)).1) (fun j _ => ?_) (fun j _ j' _ h => ?_)
      (fun b hb => ?_)
    · simpa using mem_blockVerts_token x v j
    · exact token_block_injective hx v h
    · obtain ⟨j, hj⟩ := exists_token_of_mem (mem_filter.1 hb).2
      exact ⟨j, mem_univ _, hj⟩
  simpa using h.symm

/-- The family of a simple arrangement, a state with degree `q`. -/
def family (x : Arr n q k r) (hx : IsSimple x) : State n r q :=
  ⟨univ.image (blockEdge x hx), fun v => by
    rw [filter_image, card_image_of_injective _ (blockEdge_injective hx)]
    exact card_blocks_containing hx v⟩

theorem mem_family_iff {x : Arr n q k r} {hx : IsSimple x} {e : Edge n r} :
    e ∈ (family x hx).val ↔ ∃ b, blockEdge x hx b = e := by
  simp [family]

/-- Simple arrangements. -/
abbrev SimpleArr (n q k r : ℕ) := {x : Arr n q k r // IsSimple x}

/-- The arrangements over a fixed family `F`. -/
def Fiber (n q k r : ℕ) (F : State n r q) := {x : SimpleArr n q k r // family x.1 x.2 = F}

noncomputable instance (n q k r : ℕ) : Fintype (SimpleArr n q k r) := by
  classical exact Subtype.fintype _

noncomputable instance (F : State n r q) : Fintype (Fiber n q k r F) := by
  classical unfold Fiber; exact Subtype.fintype _

/-- The three labelings: blocks, seats within edges, tokens at occurrences. -/
abbrev Labels (k : ℕ) (F : State n r q) :=
  (Fin k ≃ F.val) × (∀ e : F.val, Fin r ≃ e.1.val) ×
    (∀ v : Fin n, Fin q ≃ {e : F.val // v ∈ e.1.val})

/-! ### From an arrangement to its labelings -/

section Forward

variable {F : State n r q} (x : Fiber n q k r F)

theorem family_val : (family x.1.1 x.1.2).val = F.val := congrArg Subtype.val x.2

theorem mem_fiber_iff {e : Edge n r} : e ∈ F.val ↔ ∃ b, blockEdge x.1.1 x.1.2 b = e := by
  rw [← family_val x]; exact mem_family_iff

theorem blockEdge_mem (b : Fin k) : blockEdge x.1.1 x.1.2 b ∈ F.val :=
  (mem_fiber_iff x).2 ⟨b, rfl⟩

/-- Blocks to edges. -/
noncomputable def blockLabel : Fin k ≃ F.val :=
  Equiv.ofBijective (fun b => ⟨blockEdge x.1.1 x.1.2 b, blockEdge_mem x b⟩)
    ⟨fun _ _ h => blockEdge_injective x.1.2 (congrArg Subtype.val h), fun e => by
      obtain ⟨b, hb⟩ := (mem_fiber_iff x).1 e.2
      exact ⟨b, Subtype.ext hb⟩⟩

theorem blockLabel_val (b : Fin k) : (blockLabel x b).1 = blockEdge x.1.1 x.1.2 b := rfl

theorem blockEdge_symm (e : F.val) : blockEdge x.1.1 x.1.2 ((blockLabel x).symm e) = e.1 := by
  rw [← blockLabel_val, Equiv.apply_symm_apply]

theorem blockVerts_symm (e : F.val) : blockVerts x.1.1 ((blockLabel x).symm e) = e.1.val :=
  congrArg Subtype.val (blockEdge_symm x e)

/-- Seats of a block to the vertices of its edge. -/
noncomputable def seatLabel (e : F.val) : Fin r ≃ e.1.val :=
  Equiv.ofBijective
    (fun i => ⟨vertexAt x.1.1 ((blockLabel x).symm e) i, by
      rw [← blockEdge_symm x e]; exact mem_blockVerts_iff.2 ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => x.1.2.1 _ (congrArg Subtype.val h), fun w => by
      have hw : w.1 ∈ blockVerts x.1.1 ((blockLabel x).symm e) := by
        rw [blockVerts_symm]; exact w.2
      obtain ⟨i, hi⟩ := mem_blockVerts_iff.1 hw
      exact ⟨i, Subtype.ext hi⟩⟩

theorem seatLabel_val (e : F.val) (i : Fin r) :
    (seatLabel x e i).1 = vertexAt x.1.1 ((blockLabel x).symm e) i := rfl

/-- Tokens of `v` to the edges containing `v`. -/
noncomputable def tokenLabel (v : Fin n) : Fin q ≃ {e : F.val // v ∈ e.1.val} :=
  Equiv.ofBijective
    (fun j => ⟨blockLabel x (x.1.1 (v, j)).1, by
      rw [blockLabel_val]; exact mem_blockVerts_token _ v j⟩)
    ⟨fun _ _ h => token_block_injective x.1.2 v
        ((blockLabel x).injective (congrArg Subtype.val h)), fun e => by
      have hv : v ∈ blockVerts x.1.1 ((blockLabel x).symm e.1) := by
        rw [blockVerts_symm]; exact e.2
      obtain ⟨j, hj⟩ := exists_token_of_mem hv
      exact ⟨j, Subtype.ext (by simp only; rw [hj, Equiv.apply_symm_apply])⟩⟩

theorem tokenLabel_val (v : Fin n) (j : Fin q) :
    (tokenLabel x v j).1 = blockLabel x (x.1.1 (v, j)).1 := rfl

end Forward

/-- The labelings of an arrangement over `F`. -/
noncomputable def toLabels {F : State n r q} (x : Fiber n q k r F) : Labels k F :=
  (blockLabel x, seatLabel x, tokenLabel x)

/-! ### From labelings to an arrangement -/

section Backward

variable {F : State n r q} (L : Labels k F)

private theorem tau_symm_congr {V v : Fin n} (hV : V = v) {e e' : F.val} (he : e = e')
    (h : V ∈ e.1.val) (h' : v ∈ e'.1.val) :
    (L.2.2 V).symm ⟨e, h⟩ = (L.2.2 v).symm ⟨e', h'⟩ := by
  subst hV he; rfl

private theorem sigma_symm_congr {e e' : F.val} (he : e = e') {w w' : Fin n} (hw : w = w')
    (h : w ∈ e.1.val) (h' : w' ∈ e'.1.val) :
    (L.2.1 e).symm ⟨w, h⟩ = (L.2.1 e').symm ⟨w', h'⟩ := by
  subst he hw; rfl

/-- The arrangement with the given labelings. -/
def ofLabels : Arr n q k r where
  toFun t := (L.1.symm (L.2.2 t.1 t.2).1, (L.2.1 (L.2.2 t.1 t.2).1).symm ⟨t.1, (L.2.2 t.1 t.2).2⟩)
  invFun s := ((L.2.1 (L.1 s.1) s.2).1,
    (L.2.2 (L.2.1 (L.1 s.1) s.2).1).symm ⟨L.1 s.1, (L.2.1 (L.1 s.1) s.2).2⟩)
  left_inv t := by
    obtain ⟨v, j⟩ := t
    have h1 : (L.2.1 (L.1 (L.1.symm (L.2.2 v j).1))
        ((L.2.1 (L.2.2 v j).1).symm ⟨v, (L.2.2 v j).2⟩)).1 = v := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Prod.ext h1 ?_
    simp only
    rw [tau_symm_congr L h1 (Equiv.apply_symm_apply _ _) _ (L.2.2 v j).2]
    simp
  right_inv s := by
    obtain ⟨b, i⟩ := s
    simp only
    have h1 : ∀ V (hV : V ∈ (L.1 b).1.val),
        (L.2.2 V ((L.2.2 V).symm ⟨L.1 b, hV⟩)).1 = L.1 b := by
      intro V hV; rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp only; rw [h1, Equiv.symm_apply_apply]
    · simp only
      rw [sigma_symm_congr L (h1 _ (L.2.1 (L.1 b) i).2) rfl _ (L.2.1 (L.1 b) i).2]
      simp

theorem vertexAt_ofLabels (b : Fin k) (i : Fin r) :
    vertexAt (ofLabels L) b i = (L.2.1 (L.1 b) i).1 := rfl

theorem blockVerts_ofLabels (b : Fin k) : blockVerts (ofLabels L) b = (L.1 b).1.val := by
  ext w
  rw [mem_blockVerts_iff]
  simp only [vertexAt_ofLabels]
  constructor
  · rintro ⟨i, rfl⟩; exact (L.2.1 (L.1 b) i).2
  · intro hw
    exact ⟨(L.2.1 (L.1 b)).symm ⟨w, hw⟩, by simp⟩

theorem isSimple_ofLabels : IsSimple (ofLabels L) := by
  refine ⟨fun b i i' h => ?_, fun b b' h => ?_⟩
  · simp only [vertexAt_ofLabels] at h
    exact (L.2.1 (L.1 b)).injective (Subtype.ext h)
  · rw [blockVerts_ofLabels, blockVerts_ofLabels] at h
    exact L.1.injective (Subtype.ext (Subtype.ext h))

theorem blockEdge_ofLabels (b : Fin k) :
    blockEdge (ofLabels L) (isSimple_ofLabels L) b = (L.1 b).1 :=
  Subtype.ext (blockVerts_ofLabels L b)

theorem family_ofLabels : family (ofLabels L) (isSimple_ofLabels L) = F := by
  apply Subtype.ext
  ext e
  rw [mem_family_iff]
  simp only [blockEdge_ofLabels]
  constructor
  · rintro ⟨b, rfl⟩; exact (L.1 b).2
  · intro he; exact ⟨L.1.symm ⟨e, he⟩, by simp⟩

/-- The arrangement over `F` with the given labelings. -/
def fiberOfLabels : Fiber n q k r F :=
  ⟨⟨ofLabels L, isSimple_ofLabels L⟩, family_ofLabels L⟩

theorem blockLabel_fiberOfLabels : blockLabel (fiberOfLabels L) = L.1 := by
  exact Equiv.ext fun b => Subtype.ext (blockEdge_ofLabels L b)

theorem toLabels_fiberOfLabels : toLabels (fiberOfLabels L) = L := by
  have hβ := blockLabel_fiberOfLabels L
  refine Prod.ext hβ (Prod.ext ?_ ?_)
  · funext e; apply Equiv.ext; intro i; apply Subtype.ext
    show vertexAt (ofLabels L) ((blockLabel (fiberOfLabels L)).symm e) i = _
    rw [hβ, vertexAt_ofLabels, Equiv.apply_symm_apply]
  · funext v; apply Equiv.ext; intro j; apply Subtype.ext
    show blockLabel (fiberOfLabels L) ((ofLabels L) (v, j)).1 = _
    rw [hβ]
    show L.1 (L.1.symm (L.2.2 v j).1) = _
    rw [Equiv.apply_symm_apply]

end Backward

theorem toLabels_injective {F : State n r q} :
    Injective (toLabels : Fiber n q k r F → Labels k F) := by
  intro x y hxy
  have hβ : blockLabel x = blockLabel y := congrArg Prod.fst hxy
  have hσ : seatLabel x = seatLabel y := congrArg (fun L => L.2.1) hxy
  have hτ : tokenLabel x = tokenLabel y := congrArg (fun L => L.2.2) hxy
  have hv : ∀ b i, vertexAt x.1.1 b i = vertexAt y.1.1 b i := by
    intro b i
    have := congrArg (fun σ => (σ (blockLabel x b) i).1) hσ
    simp only [seatLabel_val, Equiv.symm_apply_apply] at this
    rw [this, hβ, Equiv.symm_apply_apply]
  have hsymm : x.1.1.symm = y.1.1.symm := by
    ext ⟨b, i⟩ : 1
    have h1 : (x.1.1.symm (b, i)).1 = (y.1.1.symm (b, i)).1 := hv b i
    have hxu : x.1.1 (x.1.1.symm (b, i)) = (b, i) := by simp
    have hyw : y.1.1 (y.1.1.symm (b, i)) = (b, i) := by simp
    generalize x.1.1.symm (b, i) = u at h1 hxu ⊢
    generalize y.1.1.symm (b, i) = w at h1 hyw ⊢
    obtain ⟨v, j⟩ := u
    obtain ⟨v', j'⟩ := w
    simp only at h1
    subst h1
    have hx : (tokenLabel x v j).1 = blockLabel x b := by rw [tokenLabel_val, hxu]
    have hy : (tokenLabel y v j').1 = blockLabel y b := by rw [tokenLabel_val, hyw]
    rw [hτ] at hx
    rw [← hβ] at hy
    have : tokenLabel y v j = tokenLabel y v j' := Subtype.ext (hx.trans hy.symm)
    rw [(tokenLabel y v).injective this]
  apply Subtype.ext; apply Subtype.ext
  calc x.1.1 = x.1.1.symm.symm := rfl
    _ = y.1.1.symm.symm := by rw [hsymm]
    _ = y.1.1 := rfl

/-- **Fiber equivalence.** Arrangements over `F` correspond to the triples of
block, seat and token labelings. -/
noncomputable def fiberEquiv (F : State n r q) : Fiber n q k r F ≃ Labels k F :=
  Equiv.ofBijective toLabels
    ⟨toLabels_injective, fun L => ⟨fiberOfLabels L, toLabels_fiberOfLabels L⟩⟩

theorem card_occurrences (F : State n r q) (v : Fin n) :
    Fintype.card {e : F.val // v ∈ e.1.val} = q := by
  classical
  rw [Fintype.card_subtype]
  refine (card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun e he => ?_)).trans (F.property v)
  · exact mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩
  · exact ⟨⟨e, (mem_filter.1 he).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩, rfl⟩

theorem card_labels (F : State n r q) (hk : F.val.card = k) :
    Fintype.card (Labels k F) = k.factorial * r.factorial ^ k * q.factorial ^ n := by
  classical
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_equiv (Equiv.refl _ |>.trans
      (Fintype.equivOfCardEq (by simp [hk]))), Fintype.card_fin, Fintype.card_pi,
    Fintype.card_pi]
  have h1 : ∀ e : F.val, Fintype.card (Fin r ≃ e.1.val) = r.factorial := by
    intro e
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [e.1.2])), Fintype.card_fin]
  have h2 : ∀ v : Fin n, Fintype.card (Fin q ≃ {e : F.val // v ∈ e.1.val}) = q.factorial := by
    intro v
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [card_occurrences]; simp)),
      Fintype.card_fin]
  simp only [h1, h2, prod_const, card_univ, Fintype.card_coe, hk, Fintype.card_fin]
  ring

/-- **Fiber count** `k! (r!)^k (q!)^n` (main.tex L135). -/
theorem card_fiber (F : State n r q) (hk : F.val.card = k) :
    Fintype.card (Fiber n q k r F) = k.factorial * r.factorial ^ k * q.factorial ^ n := by
  classical
  rw [Fintype.card_congr (fiberEquiv F), card_labels F hk]

/-- `|F| = k` from `k r = n q` and `r > 0`, via `State.r_mul_card`. -/
theorem card_eq_of_mul (F : State n r q) (hr : 0 < r) (hkr : k * r = n * q) :
    F.val.card = k := by
  have := F.r_mul_card
  rw [← hkr, mul_comm k] at this
  exact Nat.eq_of_mul_eq_mul_left hr this

/-- Simple arrangements split into fibers over states. -/
noncomputable def simpleArrEquivSigma :
    SimpleArr n q k r ≃ Σ F : State n r q, Fiber n q k r F :=
  (Equiv.sigmaFiberEquiv (fun x : SimpleArr n q k r => family x.1 x.2)).symm

/-- **Pushforward.** The counting sum over simple arrangements of a pulled-back
function is `k! (r!)^k (q!)^n` times the counting sum over states. -/
theorem sum_family [Fintype (State n r q)] (hr : 0 < r) (hkr : k * r = n * q)
    (f : State n r q → ℝ) :
    ∑ x : SimpleArr n q k r, f (family x.1 x.2) =
      (k.factorial * r.factorial ^ k * q.factorial ^ n : ℕ) * ∑ F : State n r q, f F := by
  classical
  rw [← Equiv.sum_comp simpleArrEquivSigma.symm, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  have hc : ∀ y : Fiber n q k r F,
      f (family (simpleArrEquivSigma.symm ⟨F, y⟩).1 (simpleArrEquivSigma.symm ⟨F, y⟩).2) =
        f F := fun y => congrArg f y.2
  rw [sum_congr rfl fun y _ => hc y, sum_const, card_univ,
    card_fiber F (card_eq_of_mul F hr hkr), nsmul_eq_mul]

/-- Uniform average form: the mean over simple arrangements of `f ∘ family` equals
the mean over states, provided some simple arrangement exists. -/
theorem mean_family [Fintype (State n r q)] (hr : 0 < r) (hkr : k * r = n * q)
    (f : State n r q → ℝ) :
    (∑ x : SimpleArr n q k r, f (family x.1 x.2)) / Fintype.card (SimpleArr n q k r) =
      (∑ F : State n r q, f F) / Fintype.card (State n r q) := by
  classical
  have hcard := sum_family hr hkr (fun _ => (1 : ℝ))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hcard
  rw [sum_family hr hkr f, hcard]
  have hpos : (0 : ℝ) < (k.factorial * r.factorial ^ k * q.factorial ^ n : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  rcases Nat.eq_zero_or_pos (Fintype.card (State n r q)) with h0 | h0
  · simp [h0]
  · field_simp
    ring

end P12S1
end RHM
