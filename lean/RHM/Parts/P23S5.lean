import RHM.Patterns
import RHM.Parts.P23S3

namespace RHM.Parts.P23S5
open Finset Filter P12S1 P19S1 P23S1 P23S3 MatrixBounds
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m h k q : ℕ}

abbrev V (h m : ℕ) := Fin h ⊕ Fin (4*(m+1))
def freeEmb (h m : ℕ) : Fin (4*(m+1)) ↪ V h m := ⟨Sum.inr, Sum.inr_injective⟩
def rootEmb (h m : ℕ) : Fin h ↪ V h m := ⟨Sum.inl, Sum.inl_injective⟩
def rootSet (h m : ℕ) := univ.map (rootEmb h m)
def fc (h m : ℕ) (b : Fin 4 × Fin 3) : Finset (V h m) :=
  (fEdge (id : Tup (4*(m+1)) m) b).map (freeEmb h m)
def gc (h m : ℕ) (b : Fin 4 × Fin 2) : Finset (V h m) :=
  if b.2 = 0 then (cross (id : Tup (4*(m+1)) m) (b.1,b.1)).map (freeEmb h m)
  else insert (Sum.inr (finProdFinEquiv (b.1,0)))
    (insert (Sum.inr (finProdFinEquiv (b.1+1,0))) (rootSet h m))

lemma id_good : P23S2.Good (∅ : Finset (Fin (4*(m+1)))) (id : Tup (4*(m+1)) m) :=
  ⟨Function.injective_id, by simp⟩

lemma fc_card (b : Fin 4 × Fin 3) : (fc h m b).card = m+1 := by
  rw [fc, card_map]
  exact cross_card id_good _

lemma gc_card (hh : h+1=m) (b : Fin 4 × Fin 2) : (gc h m b).card = m+1 := by
  unfold gc
  split
  · rw [card_map]; exact cross_card id_good _
  · have ne : (Sum.inr (finProdFinEquiv (b.1, (0 : Fin (m+1)))) : V h m) ≠
        (Sum.inr (finProdFinEquiv (b.1+1, (0 : Fin (m+1))))) := by
      intro he
      have he := congrArg Prod.fst (finProdFinEquiv.injective (Sum.inr_injective he))
      exact (by decide : ∀ i : Fin 4, i ≠ i+1) b.1 he
    simp [rootSet, rootEmb, card_insert_of_not_mem, ne, hh.symm]

lemma fc_free (b : Fin 4 × Fin 3) : ∃ j, Sum.inr j ∈ fc h m b := by
  obtain ⟨j,hj⟩ := fEdge_free (n := 4*(m+1)) (m := m) b
  exact ⟨j, mem_map.mpr ⟨j,hj id,rfl⟩⟩

lemma gc_free (b : Fin 4 × Fin 2) : ∃ j, Sum.inr j ∈ gc h m b := by
  refine ⟨finProdFinEquiv (b.1,0), ?_⟩
  unfold gc
  split
  · exact mem_map.mpr ⟨_,mem_insert_self _ _,rfl⟩
  · exact mem_insert_self _ _

/-- Realization commutes with the concrete crossed-edge construction. -/
lemma fc_map (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (4*(m+1))) (b : Fin 4 × Fin 3) :
    (fc h m b).map (RHM.Patterns.assign a u) =
      fEdge (fun j => RHM.Patterns.label a (u j)) b := by
  ext v
  simp [fc, fEdge, cross, rest, tailV, pick, freeEmb, RHM.Patterns.assign]

lemma gc_map (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (4*(m+1))) (b : Fin 4 × Fin 2) :
    (gc h m b).map (RHM.Patterns.assign a u) =
      gEdge (univ.map a) (fun j => RHM.Patterns.label a (u j)) b := by
  unfold gc gEdge
  split
  · ext v
    simp [cross,rest,tailV,pick,freeEmb,RHM.Patterns.assign]
  · simp [map_insert,rootSet,Finset.map_map,rootEmb,RHM.Patterns.assign,rooted,pick]


def fslot (h m : ℕ) (b : Fin 4 × Fin 3) : RHM.Patterns.Slot (m+1) h (4*(m+1)) :=
  ⟨fc h m b, fc_card b⟩
def gslot (h m : ℕ) (hh : h+1=m) (b : Fin 4 × Fin 2) :
    RHM.Patterns.Slot (m+1) h (4*(m+1)) := ⟨gc h m b, gc_card hh b⟩

def fPattern (h m : ℕ) (a : Fin 4 → Fin 4) : RHM.Patterns.Pattern (m+1) h (4*(m+1)) where
  present := (fMask a).image (fslot h m)
  absent := ∅
  disjoint := disjoint_empty_right _
  free := by
    intro e he
    simp only [union_empty] at he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact fc_free b

def gPattern (h m : ℕ) (hh : h+1=m) (a : Fin 4 → Fin 2) :
    RHM.Patterns.Pattern (m+1) h (4*(m+1)) where
  present := (gMask a).image (gslot h m hh)
  absent := ∅
  disjoint := disjoint_empty_right _
  free := by
    intro e he
    simp only [union_empty] at he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact gc_free b

lemma draw_good (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (4*(m+1))) :
    P23S2.Good (univ.map a) (fun j => RHM.Patterns.label a (u j)) := by
  refine ⟨(RHM.Patterns.label a).injective.comp u.injective, ?_⟩
  intro j hj
  obtain ⟨i,hi,he⟩ := mem_map.mp hj
  exact RHM.Patterns.avoids a i (u j) he

lemma fslot_injective (hm : 0 < m) : Function.Injective (fslot h m) := by
  intro b c he
  have he := congrArg Subtype.val he
  have he := Finset.map_injective (freeEmb h m) he
  exact F_distinct hm id_good he

lemma gslot_injective (hm : 0 < m) (hh : h+1=m)
    (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (4*(m+1))) :
    Function.Injective (gslot h m hh) := by
  intro b c he
  have he := congrArg (fun e : RHM.Patterns.Slot (m+1) h (4*(m+1)) =>
    e.val.map (RHM.Patterns.assign a u)) he
  simp only [gslot, gc_map] at he
  exact gEdge_injective hm (draw_good a u) he

/-- Draws and the complement-valued embeddings used by 23-3 are equipotent. -/
def complementEquiv (a : RHM.Patterns.Roots n h) :
    Fin (n-h) ≃ {v : Fin n // v ∉ univ.map a} :=
  (RHM.Patterns.outside a).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (by intro v; simp [map_eq_image]))

def drawEquiv (a : RHM.Patterns.Roots n h) :
    RHM.Patterns.Draw n h (4*(m+1)) ≃ Emb m (univ.map a) :=
  Equiv.embeddingCongr (Equiv.refl _) (complementEquiv a)

lemma drawEquiv_val (a : RHM.Patterns.Roots n h)
    (u : RHM.Patterns.Draw n h (4*(m+1))) (j : Fin (4*(m+1))) :
    ((drawEquiv a u) j).val = RHM.Patterns.label a (u j) := rfl

lemma mean_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℝ) (g : β → ℝ) (he : ∀ x, f x = g (e x)) : mean f = mean g := by
  unfold mean
  rw [Fintype.sum_equiv e f g he, Fintype.card_congr e]

/-- General bridge from a fixed slot pattern to the actual tuple average. -/
lemma pattern_test {A : Type} [DecidableEq A]
    (z : SimpleArr n q k (m+1))
    (a : RHM.Patterns.Roots n h)
    (B : Finset A) (slot : A → RHM.Patterns.Slot (m+1) h (4*(m+1)))
    (inj : Function.Injective slot)
    (free : ∀ b, ∃ j, Sum.inr j ∈ (slot b).val)
    (e : Tup n m → A → Finset (Fin n))
    (real : ∀ u b, (slot b).val.map (RHM.Patterns.assign a u) =
      e (fun j => RHM.Patterns.label a (u j)) b) :
    pattern z (univ.map a) e B =
      RHM.Patterns.test ⟨n,m+1,q⟩ ⟨B.image slot, ∅, disjoint_empty_right _, by
        intro v hv
        simp only [union_empty] at hv
        obtain ⟨b,_hb,rfl⟩ := mem_image.mp hv
        exact free b⟩ rfl (family z.val z.property) a := by
  rw [pattern_mean]
  symm
  unfold RHM.Patterns.test
  apply mean_equiv (drawEquiv a)
  intro u
  simp only [prod_empty, mul_one]
  rw [prod_image (fun b _ c _ he => inj he)]
  apply prod_congr rfl
  intro b hb
  simp only [drawEquiv_val]
  unfold Observables.ind present edges stateEdges RHM.Patterns.realize
  simp only [Finset.mem_map]
  congr 1
  rw [← real u b]
  apply propext
  constructor
  · intro he
    exact ⟨_,he,rfl⟩
  · rintro ⟨v,hv,he⟩
    have : v = ⟨(slot b).val.map (RHM.Patterns.assign a u), by rw [card_map,(slot b).property]⟩ := Subtype.ext he
    simpa [this] using hv

/-- Fixed finite families; roots are maximized inside Patterns.error. -/
def fCases (m : ℕ) (a : Fin 4 → Fin 4) : RHM.Patterns.Case (m+1) :=
  ⟨0,4*(m+1),fPattern 0 m a⟩
def gCases (m : ℕ) (hm : 0 < m) (a : Fin 4 → Fin 2) : RHM.Patterns.Case (m+1) :=
  ⟨m-1,4*(m+1),gPattern (m-1) m (by omega) a⟩

def epsilon (s : Parameters) (m : ℕ) := RHM.Patterns.worst s (fCases m)
def delta (s : Parameters) (m : ℕ) (hm : 0 < m) := RHM.Patterns.worst s (gCases m hm)

lemma epsilon_nonneg (s : Parameters) (m : ℕ) (x : X s) : 0 ≤ epsilon s m x :=
  RHM.Patterns.worst_nonneg s _ x
lemma delta_nonneg (s : Parameters) (m : ℕ) (hm : 0 < m) (x : X s) : 0 ≤ delta s m hm x :=
  RHM.Patterns.worst_nonneg s _ x

def rootEnum (R : Finset (Fin n)) (hh : R.card = h) : RHM.Patterns.Roots n h :=
  (Fintype.equivOfCardEq (show Fintype.card (Fin h) = Fintype.card R by simp [hh])).toEmbedding.trans
    (Function.Embedding.subtype _)

lemma rootEnum_range (R : Finset (Fin n)) (hh : R.card = h) :
    univ.map (rootEnum R hh) = R := by
  ext v
  simp only [Finset.mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (Fintype.equivOfCardEq (show Fintype.card (Fin h) = Fintype.card R by simp [hh]) i).property
  · intro hv
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin h) = Fintype.card R by simp [hh])
    refine ⟨e.symm ⟨v,hv⟩, ?_⟩
    change (e (e.symm ⟨v,hv⟩)).val = v
    simp

lemma f_bound (z : SimpleArr n q k (m+1)) (hm : 0 < m) (a : Fin 4 → Fin 4) :
    |pattern z ∅ fEdge (fMask a) - (Parameters.p ⟨n,m+1,q⟩)^(fMask a).card| ≤
      epsilon ⟨n,m+1,q⟩ m (family z.val z.property) := by
  let root : RHM.Patterns.Roots n 0 := rootEnum ∅ rfl
  have hroot : univ.map root = ∅ := rootEnum_range ∅ rfl
  have eq := pattern_test z root (fMask a) (fslot 0 m) (fslot_injective hm)
    (fc_free) fEdge (fc_map root)
  rw [hroot] at eq
  change pattern z ∅ fEdge (fMask a) = RHM.Patterns.test ⟨n,m+1,q⟩
    (fPattern 0 m a) rfl (family z.val z.property) root at eq
  have pred : RHM.Patterns.predict ⟨n,m+1,q⟩ (fPattern 0 m a) =
      (Parameters.p ⟨n,m+1,q⟩)^(fMask a).card := by
    simp only [RHM.Patterns.predict,fPattern,card_empty,pow_zero,mul_one]
    rw [card_image_of_injective _ (fslot_injective hm)]
  calc
    _ = |RHM.Patterns.test ⟨n,m+1,q⟩ (fPattern 0 m a) rfl (family z.val z.property) root -
        RHM.Patterns.predict ⟨n,m+1,q⟩ (fPattern 0 m a)| := by rw [← eq,pred]
    _ ≤ _ := RHM.Patterns.selected_le ⟨n,m+1,q⟩ (fCases m) rfl
      (family z.val z.property) a root

lemma g_bound (z : SimpleArr n q k (m+1)) (hm : 0 < m)
    (room : m-1 + 4*(m+1) ≤ n) (R : Finset (Fin n)) (hh : R.card+1=m)
    (a : Fin 4 → Fin 2) :
    |pattern z R (gEdge R) (gMask a) - (Parameters.p ⟨n,m+1,q⟩)^(gMask a).card| ≤
      delta ⟨n,m+1,q⟩ m hm (family z.val z.property) := by
  have card : R.card = m-1 := by omega
  let root := rootEnum R card
  have hroot : univ.map root = R := rootEnum_range R card
  let u : RHM.Patterns.Draw n (m-1) (4*(m+1)) :=
    ⟨Fin.castLE (by omega), fun _ _ he => Fin.ext (congrArg (fun j : Fin (n-(m-1)) => j.val) he)⟩
  have inj := gslot_injective hm (show m-1+1=m by omega) root u
  have eq := pattern_test z root (gMask a) (gslot (m-1) m (by omega)) inj
    gc_free (gEdge (univ.map root)) (gc_map root)
  rw [hroot] at eq
  change pattern z R (gEdge R) (gMask a) = RHM.Patterns.test ⟨n,m+1,q⟩
    (gPattern (m-1) m (by omega) a) rfl (family z.val z.property) root at eq
  have pred : RHM.Patterns.predict ⟨n,m+1,q⟩ (gPattern (m-1) m (by omega) a) =
      (Parameters.p ⟨n,m+1,q⟩)^(gMask a).card := by
    simp only [RHM.Patterns.predict,gPattern,card_empty,pow_zero,mul_one]
    rw [card_image_of_injective _ inj]
  calc
    _ = |RHM.Patterns.test ⟨n,m+1,q⟩ (gPattern (m-1) m (by omega) a) rfl (family z.val z.property) root -
        RHM.Patterns.predict ⟨n,m+1,q⟩ (gPattern (m-1) m (by omega) a)| := by rw [← eq,pred]
    _ ≤ _ := RHM.Patterns.selected_le ⟨n,m+1,q⟩ (gCases m hm) rfl
      (family z.val z.property) a root

/-- Statewise normalized handoff to 23-6, with no assumed pattern deviation. -/
theorem normalized_traces (z : SimpleArr n q k (m+1)) (hm : 0 < m)
    (hn : 0 < n) (hq : 0 < q) (room : m-1+4*(m+1) ≤ n)
    (hsmall : Parameters.q ⟨n,m+1,q⟩ = q)
    (hp1 : Parameters.p ⟨n,m+1,q⟩ ≤ 1) :
    let s : Parameters := ⟨n,m+1,q⟩
    let x := family z.val z.property
    traceFour (Fmat (edges z) s.p (Seats.label z) (P23S1.residual z)) / ((n:ℝ)*q)^4 ≤
      cost n (m+1) 0 s.p (256*epsilon s m x) ∧
    ∀ R : {R : Finset (Fin n) // R.card+1=m},
      traceFour (Gmat (edges z) s.p (Seats.label z) R.val) / ((n:ℝ)*q)^4 ≤
        cost n (m+1) (m-1) s.p (16*delta s m hm x) := by
  dsimp only
  have pos : 0 < ((n:ℝ)*q)^4 := by positivity
  have h := interior_traces z hn (show (0:ℝ) < q by exact_mod_cast hq) rfl
    (show Parameters.p ⟨n,m+1,q⟩ = (m.factorial:ℝ)*q/(n:ℝ)^m by simp [Parameters.p,hsmall])
    hp1 (epsilon_nonneg _ _ _) (delta_nonneg _ _ hm _)
    (f_bound z hm) (g_bound z hm room)
  exact ⟨(div_le_iff₀ pos).mpr h.1, fun R => (div_le_iff₀ pos).mpr (h.2 R)⟩

/-- The only concentration limit assumed here is the input from ticket 20. -/
theorem errors_limit (m : ℕ) (hm : 0 < m)
    (P : ℕ → Parameters) (L : ∀ n, (X (P n) → ℝ) → ℝ)
    (K D η : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hu : RHM.Patterns.Interior (m+1) P η)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (L n) K D)
    (h20 : Tendsto (fun n => L n (RHM.Patterns.xi (P n))) atTop (nhds 0)) :
    Tendsto (fun n => L n (epsilon (P n) m)) atTop (nhds 0) ∧
    Tendsto (fun n => L n (delta (P n) m hm)) atTop (nhds 0) := by
  constructor
  · exact RHM.Patterns.union_limit (fCases m) (by omega) P L K D η hη hK hD hu hw h20
  · exact RHM.Patterns.union_limit (gCases m hm) (by omega) P L K D η hη hK hD hu hw h20

end
end RHM.Parts.P23S5
