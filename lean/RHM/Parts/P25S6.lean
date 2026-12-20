import RHM.Parts.P25S2
import RHM.Parts.P23S5
import RHM.Parts.P20S9
import RHM.Parts.P28S3

namespace RHM.Parts.P25S6
open Finset Filter P12S1 P12S2 Seats P25S2 P25S1 P23S1 P19S1 Pairs
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n m h q k : ℕ}

/-- Enumerate the union of the two input blocks without repeating common vertices. -/
abbrev V (h m : ℕ) := Fin h ⊕ Fin (m+1)
def root (m : ℕ) : Fin h ↪ V h m := ⟨Sum.inl,Sum.inl_injective⟩
def fresh (h : ℕ) (j : Option (Fin m)) : V h m := Sum.inr ((finSuccEquiv m).symm j)
def tailSet (h m : ℕ) : Finset (V h m) := univ.image fun j => fresh h (some j)

def five {α : Type} [DecidableEq α] (v a b : α) (C A B : Finset α) : Fin 5 → Finset α :=
  ![insert v C, insert v A, insert v B, insert a C, insert b C]

lemma five_inj {α : Type} [DecidableEq α] {v a b : α} {C A B : Finset α}
    (vc : v ∉ C) (va : v ∉ A) (vb : v ∉ B) (ac : a ∉ C)
    (ab : a ≠ b) (vx : v ≠ a) (vy : v ≠ b) (ca : C ≠ A) (cb : C ≠ B) (ne : A ≠ B) :
    Function.Injective (five v a b C A B) := by
  have diff {U W : Finset α} (u : v ∉ U) (w : v ∉ W) (e : U ≠ W) :
      insert v U ≠ insert v W := fun t => e (by simpa [u,w] using congrArg (fun S => erase S v) t)
  have out (U : Finset α) {x : α} (e : v ≠ x) : insert v U ≠ insert x C := by
    intro t
    have hv : v ∈ insert x C := t ▸ mem_insert_self _ _
    simp [e,vc] at hv
  have last : insert a C ≠ insert b C := by
    intro t
    have ha : a ∈ insert b C := t ▸ mem_insert_self _ _
    simp [ab,ac] at ha
  have xy := diff vc va ca
  have xz := diff vc vb cb
  have yz := diff va vb ne
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [five] at e ⊢ <;>
    first | exact xy e | exact xy e.symm | exact xz e | exact xz e.symm |
      exact yz e | exact yz e.symm | exact last e | exact last e.symm |
      exact out _ vx e | exact out _ vx e.symm | exact out _ vy e | exact out _ vy e.symm

def raw (m : ℕ) (a b : Fin h) (A B : Finset (Fin h)) :=
  five (fresh h (m := m) none) (Sum.inl a) (Sum.inl b) (tailSet h m)
    (A.map (root m)) (B.map (root m))

lemma raw_spec (hm : 0 < m) (a b : Fin h) (A B : Finset (Fin h))
    (ha : A.card = m) (hb : B.card = m) (ab : a ≠ b) (ne : A ≠ B) :
    Function.Injective (raw m a b A B) ∧
    ∀ i, (raw m a b A B i).card = m+1 ∧ ∃ j, Sum.inr j ∈ raw m a b A B i := by
  let j : Fin m := ⟨0,hm⟩
  have inj : Function.Injective (fun i : Fin m => fresh h (some i)) := by
    intro i l e
    simpa [fresh] using e
  have hc : (tailSet h m).card = m := by
    rw [tailSet,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have vc : fresh h (m := m) none ∉ tailSet h m := by simp [tailSet,fresh]
  have dis (x : Fin h) : Sum.inl x ∉ tailSet h m := by simp [tailSet,fresh]
  have out (S : Finset (Fin h)) (l : Option (Fin m)) :
      fresh h l ∉ S.map (root m) := by simp [fresh,root]
  have mem : fresh h (some j) ∈ tailSet h m := mem_image_of_mem _ (mem_univ j)
  have diff (S : Finset (Fin h)) : tailSet h m ≠ S.map (root m) :=
    fun e => out S _ (e ▸ mem)
  constructor
  · exact five_inj vc (out A _) (out B _) (dis a) (by simp [ab])
      (by simp [fresh]) (by simp [fresh]) (diff A) (diff B) (fun e => ne (map_injective _ e))
  intro i
  constructor
  · fin_cases i <;> simp [raw,five,card_insert_of_not_mem,vc,dis,out,ha,hb,hc]
  · fin_cases i <;> simp only [raw,five,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_succ] <;> first
      | exact ⟨(finSuccEquiv m).symm none,mem_insert_self _ _⟩
      | exact ⟨(finSuccEquiv m).symm (some j),mem_insert_of_mem mem⟩


/-- All present-only families of at most five slots, on at most 2r roots.
Only the 16 subsets of the four holes are queried for any fixed pair. -/
abbrev Family (m h : ℕ) :=
  {B : Finset (RHM.Patterns.Slot (m+1) h (m+1)) //
    B.card ≤ 5 ∧ ∀ e ∈ B, ∃ j, Sum.inr j ∈ e.val}
abbrev Index (m : ℕ) := Σ h : Fin (2*(m+1)+1), Family m h.val
instance : Nonempty (Index m) := ⟨⟨0,∅,by simp⟩⟩

def casesFor (m : ℕ) (i : Index m) : RHM.Patterns.Case (m+1) :=
  ⟨i.1.val,m+1,i.2.val,∅,disjoint_empty_right _,by simpa using i.2.property.2⟩

abbrev delta (m : ℕ) (s : Parameters) := RHM.Patterns.worst s (casesFor m)
lemma delta_nonneg (s : Parameters) (x : P19S1.X s) : 0 ≤ delta m s x :=
  RHM.Patterns.worst_nonneg s (casesFor m) x

abbrev GoodThird (m : ℕ) (R : Finset (Fin n)) :=
  {v : Third n (m+1) // P23S2.Good R v}

def draws (a : RHM.Patterns.Roots n h) :
    RHM.Patterns.Draw n h (m+1) ≃ GoodThird m (univ.map a) :=
  (Equiv.embeddingCongr (finSuccEquiv m) (P23S5.complementEquiv a)).trans
    (P23S2.goodEquiv _).symm

lemma draw_val (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (m+1))
    (j : Option (Fin m)) :
    (draws a u).val j = RHM.Patterns.assign a u (fresh h j) := rfl

lemma draw_exists (hn : h + (m+1) ≤ n) : Nonempty (RHM.Patterns.Draw n h (m+1)) :=
  Function.Embedding.nonempty_of_card_le (by simp; omega)

lemma draw_mean (a : RHM.Patterns.Roots n h) (F : Third n (m+1) → ℝ) :
    (∑ v, if P23S2.Good (univ.map a) v then F v else 0) /
      ((n-(univ.map a).card).descFactorial (m+1) : ℝ) =
      mean (fun u : RHM.Patterns.Draw n h (m+1) => F (draws a u).val) := by
  have hc : Fintype.card (GoodThird m (univ.map a)) =
      (n-(univ.map a).card).descFactorial (m+1) := by
    unfold GoodThird
    rw [Fintype.card_subtype,P23S2.card_good]
    simp [Third]
  rw [← sum_filter, sum_subtype _ (fun v => show v ∈ univ.filter (P23S2.Good (univ.map a)) ↔
    P23S2.Good (univ.map a) v by simp), ← hc]
  exact (P23S5.mean_equiv (draws a) _ (fun v => F v.val) (fun _ => rfl)).symm

lemma pull (a : RHM.Patterns.Roots n h) (S : Finset (Fin n)) (sub : S ⊆ univ.map a) :
    ∃ A : Finset (Fin h), A.map a = S := by
  refine ⟨univ.filter (fun i => a i ∈ S),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hx)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩

lemma raw_map (a : RHM.Patterns.Roots n h) (u : RHM.Patterns.Draw n h (m+1))
    (i j : Fin h) (A B : Finset (Fin h)) (l : Fin 5) :
    (raw m i j A B l).map (RHM.Patterns.assign a u) =
      five ((draws a u).val none) (a i) (a j) (others (draws a u).val)
        (A.map a) (B.map a) l := by
  have ht : (tailSet h m).map (RHM.Patterns.assign a u) = others (draws a u).val := by
    rw [tailSet,map_eq_image,image_image]
    rfl
  have hr (S : Finset (Fin h)) : (S.map (root m)).map (RHM.Patterns.assign a u) = S.map a := by
    rw [Finset.map_map]; rfl
  fin_cases l <;> simp [raw,five,map_insert,ht,hr] <;> rfl


variable (x : SimpleArr n q k (m+1)) (a b : Seat k (m+1))

lemma ind_eq (e : Edge n (m+1)) (i : Fin n) (S : Finset (Fin n))
    (he : e.val = insert i S) (hi : i ∉ S) :
    Observables.ind e (family x.val x.property) = ind (edges x) S i := by
  unfold Observables.ind ind
  have iff : e.val ∈ edges x ↔ e ∈ (family x.val x.property).val := by
    constructor
    · intro h
      obtain ⟨u,hu,eu⟩ := mem_map.mp h
      exact (show u = e from Subtype.ext eu) ▸ hu
    · exact fun h => mem_map_of_mem _ h
  simp only [hi,not_false_eq_true,true_and,← he,iff]

def actual (v : Third n (m+1)) := five (v none) (label x a) (label x b) (others v)
  (P23S1.residual x a) (P23S1.residual x b)

lemma product_eq (v : Third n (m+1)) (hv : P23S2.Good (roots x a b) v)
    (e : Fin 5 → Edge n (m+1)) (he : ∀ i, (e i).val = actual x a b v i)
    (D : Finset (Fin 5)) (hd : D ⊆ holes) :
    (∏ i ∈ ({0} : Finset (Fin 5)) ∪ D, Observables.ind (e i) (family x.val x.property)) =
      ind (edges x) (others v) (v none) *
        ∏ i ∈ ({0} : Finset (Fin 5)) ∪ D, tupleTest x a b (v none) (others v) i := by
  have av : v none ∉ P23S1.residual x a :=
    fun h => hv.2 none (mem_union_left _ (mem_of_mem_erase h))
  have bv : v none ∉ P23S1.residual x b :=
    fun h => hv.2 none (mem_union_right _ (mem_of_mem_erase h))
  have vv : v none ∉ others v := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact Option.some_ne_none _ (hv.1 eq)
  have dis (i : Fin n) (hi : i ∈ roots x a b) : i ∉ others v := by
    intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hv.2 _ hi
  have va := dis _ (mem_union_left _ (label_mem x a))
  have vb := dis _ (mem_union_right _ (label_mem x b))
  have hz : (0 : Fin 5) ∉ D := fun h => (by decide : (0 : Fin 5) ∉ holes) (hd h)
  rw [show ({0} : Finset (Fin 5)) ∪ D = insert 0 D by ext; simp,prod_insert hz,prod_insert hz,ind_eq x (e 0) _ _ (he 0) vv]
  rw [show tupleTest x a b (v none) (others v) 0 = 1 from rfl,one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h := hd hi
  simp only [holes,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ind_eq x _ _ _ (he 1) av
  · exact ind_eq x _ _ _ (he 2) bv
  · exact ind_eq x _ _ _ (he 3) va
  · exact ind_eq x _ _ _ (he 4) vb


lemma active_slots (hm : 0 < m) (ha : Active s(a,b) x)
    (ρ : RHM.Patterns.Roots n h) (hr : univ.map ρ = roots x a b) :
    ∃ slot : Fin 5 → RHM.Patterns.Slot (m+1) h (m+1),
      Function.Injective slot ∧ (∀ i, ∃ j, Sum.inr j ∈ (slot i).val) ∧
      ∀ (u : RHM.Patterns.Draw n h (m+1)) i,
        (slot i).val.map (RHM.Patterns.assign ρ u) = actual x a b (draws ρ u).val i := by
  have aa : label x a ∈ univ.map ρ := by rw [hr]; exact mem_union_left _ (label_mem x a)
  have bb : label x b ∈ univ.map ρ := by rw [hr]; exact mem_union_right _ (label_mem x b)
  obtain ⟨i,_,hi⟩ := mem_map.mp aa
  obtain ⟨j,_,hj⟩ := mem_map.mp bb
  obtain ⟨A,hA⟩ := pull ρ (P23S1.residual x a)
    (by rw [hr]; exact fun _ h => mem_union_left _ (mem_of_mem_erase h))
  obtain ⟨B,hB⟩ := pull ρ (P23S1.residual x b)
    (by rw [hr]; exact fun _ h => mem_union_right _ (mem_of_mem_erase h))
  have ca : A.card = m := by rw [← card_map ρ, hA]; exact (labeled_seating x).card_Q a
  have cb : B.card = m := by rw [← card_map ρ, hB]; exact (labeled_seating x).card_Q b
  have hab := activeFree x a b ha
  have ij : i ≠ j := by
    rintro rfl
    exact hab.1 ((hi.symm.trans hj) ▸ label_mem x a)
  have ne : A ≠ B := by
    rintro rfl
    have eq := hA.symm.trans hB
    exact hab.2 (by rw [eq]; exact ((labeled_seating x).input b).2)
  obtain ⟨inj,spec⟩ := raw_spec hm i j A B ca cb ij ne
  refine ⟨fun l => ⟨raw m i j A B l,(spec l).1⟩,
    fun _ _ e => inj (congrArg Subtype.val e),fun l => (spec l).2,?_⟩
  intro u l
  simpa only [hi,hj,hA,hB,actual] using raw_map ρ u i j A B l


theorem mask_count : holes.powerset.card = 16 := by
  rw [card_powerset,show holes.card = 4 by decide]
  norm_num

/-- A single pattern test with its full input factor and no change of scale. -/
theorem tuple_case (hm : 0 < m) (ha : Active s(a,b) x)
    (D : Finset (Fin 5)) (hd : D ⊆ holes) :
    ∃ i : Index m, ∃ ρ : RHM.Patterns.Roots n (casesFor m i).roots,
    tupleAverage x a b D = RHM.Patterns.test ⟨n,m+1,q⟩ (casesFor m i).pattern rfl
      (family x.val x.property) ρ ∧
    RHM.Patterns.predict ⟨n,m+1,q⟩ (casesFor m i).pattern =
      (Parameters.mk n (m+1) q).p ^ (({0} : Finset (Fin 5)) ∪ D).card := by
  let R := roots x a b
  let ρ := P23S5.rootEnum R rfl
  have hr : univ.map ρ = roots x a b := P23S5.rootEnum_range R rfl
  obtain ⟨slot,inj,free,real⟩ := active_slots x a b hm ha ρ hr
  let B := ({0} : Finset (Fin 5)) ∪ D
  have hc : (B.image slot).card = B.card := card_image_of_injective _ inj
  have sz : (B.image slot).card ≤ 5 := by
    rw [hc]
    simpa using card_le_univ B
  have fr : ∀ e ∈ B.image slot, ∃ j, Sum.inr j ∈ e.val := by
    intro e he
    obtain ⟨l,_,rfl⟩ := mem_image.mp he
    exact free l
  let i : Index m := ⟨⟨R.card,Nat.lt_succ_of_le (root_bound x a b)⟩,B.image slot,sz,fr⟩
  refine ⟨i,ρ,?_,?_⟩
  · let F := fun v : Third n (m+1) => ind (edges x) (others v) (v none) *
      ∏ j ∈ B, tupleTest x a b (v none) (others v) j
    have eq := draw_mean ρ F
    conv at eq => lhs; simp only [hr]
    refine eq.trans ?_
    unfold RHM.Patterns.test
    apply congrArg mean
    funext u
    change F (draws ρ u).val = (∏ e ∈ B.image slot,
      Observables.ind (RHM.Patterns.realize rfl ρ u e) (family x.val x.property)) *
      ∏ e ∈ (∅ : Finset (RHM.Patterns.Slot (m+1) R.card (m+1))),
        (1 - Observables.ind (RHM.Patterns.realize rfl ρ u e) (family x.val x.property))
    rw [prod_empty,mul_one,prod_image inj.injOn]
    have changeRoot (v : Third n (m+1)) (h : P23S2.Good (univ.map ρ) v) : P23S2.Good (roots x a b) v := by rw [← hr]; exact h
    have hv := changeRoot _ (draws ρ u).property
    exact (product_eq x a b _ hv (fun j => RHM.Patterns.realize rfl ρ u (slot j))
      (real u) D hd).symm
  · simp only [RHM.Patterns.predict,casesFor,i,card_empty,pow_zero,mul_one,hc,B]

theorem ordered (hm : 0 < m) (ha : Active s(a,b) x) :
    OrderedPatterns x a b (Parameters.mk n (m+1) q).p
      (delta m ⟨n,m+1,q⟩ (family x.val x.property)) := by
  apply (orderedPatterns_iff x a b).mpr
  intro D hd
  obtain ⟨i,ρ,eq,pred⟩ := tuple_case x a b hm ha D hd
  rw [eq,← pred]
  exact RHM.Patterns.selected_le ⟨n,m+1,q⟩ (casesFor m) rfl (family x.val x.property) i ρ


lemma third_draw_exists (hn : 3*(m+1) ≤ n) :
    Nonempty (RHM.Patterns.Draw n (roots x a b).card (m+1)) := by
  apply draw_exists
  have := root_bound x a b
  omega

/-- Both arguments required by uniformSeat, with the same envelope for all pairs. -/
theorem uniform_input (hm : 0 < m) :
    (∀ y : SimpleArr n q k (m+1), 0 ≤
      lift ⟨n,m+1,q⟩ k (delta m ⟨n,m+1,q⟩) y) ∧
    ∀ (y : SimpleArr n q k (m+1)) i j, Active s(i,j) y →
      OrderedPatterns y i j (Parameters.mk n (m+1) q).p
        (lift ⟨n,m+1,q⟩ k (delta m ⟨n,m+1,q⟩) y) :=
  ⟨fun _ => delta_nonneg _ _,fun y i j => ordered y i j hm⟩

/-- The exact statement of the downstream ThirdBound without importing 25-7. -/
theorem third_bound (m : ℕ) :
    ∃ n₀ : ℕ, ∀ (s : Parameters), s.r = m+1 → Feasible s → n₀ ≤ s.n →
      ∀ (y : SimpleArr (reduced s).n (reduced s).d (s.N/s.r) (reduced s).r) a b,
      Active s(a,b) y → OrderedPatterns y a b (reduced s).p
        (lift (reduced s) (s.N/s.r) (RHM.Patterns.worst (reduced s) (casesFor m)) y) := by
  refine ⟨3*(m+1),?_⟩
  rintro ⟨n,r,d⟩ er hs _
  change r = m+1 at er
  subst r
  have hr : 2 ≤ m+1 := hs.uniformity
  exact fun y i j => ordered y i j (by omega)

section Limits
variable (P : ℕ → Parameters) (L : ∀ i, (P19S1.X (P i) → ℝ) → ℝ)
    {K D η : ℝ} (hr : 2 ≤ m+1) (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hw : ∀ᶠ i in atTop, Admissible (P i) (L i) K D)
    (hB : Tendsto (fun i => L i (Correlation.peakB (P i))) atTop (nhds 0))
include hr hη hK hD hw hB

theorem delta_zero (hn : Tendsto (fun i => (P i).n) atTop atTop)
    (hu : P20S9.Interior (m+1) P η) :
    Tendsto (fun i => L i (delta m (P i))) atTop (nhds 0) :=
  P20S9.union_zero hr hη hK hD hn hu hw hB (casesFor m)

theorem delta_limit (hu : RHM.Patterns.Interior (m+1) P η) :
    Tendsto (fun i => L i (delta m (P i))) atTop (nhds 0) := by
  have hn : Tendsto (fun i => (P i).n) atTop atTop :=
    tendsto_id.congr' (hu.mono fun _ hi => hi.1.symm)
  exact RHM.Patterns.union_limit (casesFor m) hr P L K D η hη hK hD hu hw
    (P20S9.xi_zero hr hη hn (hu.mono fun _ hi => hi.2) hw hB)

end Limits
end
end RHM.Parts.P25S6
