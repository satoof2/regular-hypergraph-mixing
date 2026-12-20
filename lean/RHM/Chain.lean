import RHM.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset



/-! Finite proposal kernels count proposals, including repeated destinations. -/
namespace RHM
noncomputable instance stateFintype (n r d : ℕ) : Fintype (State n r d) := by
  classical
  letI : Finite (State n r d) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

theorem state_edge_count_mul {n r d : ℕ} (h : State n r d) :
    h.val.card * r = n * d := by
  have hsum : (∑ v : Fin n, (h.val.filter (fun e => v ∈ e.val)).card) = n * d := by
    simp [h.property]
  have hswap : (∑ v : Fin n, (h.val.filter (fun e => v ∈ e.val)).card) =
      h.val.card * r := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite, show ∀ e : Edge n r, e.val.card = r from fun e => e.property]
  omega

theorem state_edge_count {n r d : ℕ} (h : State n r d) (hr : 0 < r) :
    h.val.card = n * d / r := by
  apply Nat.eq_div_of_mul_eq_right (by omega)
  simpa [mul_comm] using state_edge_count_mul h

theorem state_edge_count_eq {n r d : ℕ} (h k : State n r d) (hr : 0 < r) :
    h.val.card = k.val.card := by
  rw [state_edge_count h hr, state_edge_count k hr]

theorem states_eq_of_card_le_one {n r d : ℕ} (h k : State n r d)
    (hr : 0 < r) (hc : h.val.card ≤ 1) : h = k := by
  have hkcard := state_edge_count_eq h k hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hzero | hone
  · have kzero : k.val.card = 0 := by omega
    apply Subtype.ext
    simp [Finset.card_eq_zero.mp hzero, Finset.card_eq_zero.mp kzero]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
    have kone : k.val.card = 1 := by omega
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp kone
    have hef : e = f := by
      apply Subtype.ext
      ext v
      have hd1 := h.property v
      have hd2 := k.property v
      rw [he] at hd1
      rw [hf] at hd2
      simp only [Finset.filter_singleton, Finset.card_singleton,
        Finset.card_empty] at hd1 hd2
      by_cases hve : v ∈ e.val <;> by_cases hvf : v ∈ f.val <;>
        simp_all <;> omega
    apply Subtype.ext
    simp [he, hf, hef]

theorem feasible_edge_count_ge_two (s : Parameters) (hs : Feasible s)
    (h : State s.n s.r s.d) : 2 ≤ h.val.card := by
  have hr : 0 < s.r := by have h := hs.uniformity; omega
  by_contra hc
  have hsmall : h.val.card ≤ 1 := by omega
  obtain ⟨x, y, hxy⟩ := hs.two_states
  have hxsmall : x.val.card ≤ 1 := by
    rw [state_edge_count_eq x h hr]
    exact hsmall
  exact hxy (states_eq_of_card_le_one x y hr hxsmall)

theorem Parameters.m_eq_state_card (s : Parameters) (h : State s.n s.r s.d)
    (hr : 0 < s.r) : s.m = (h.val.card : ℝ) := by
  have hcount : (h.val.card : ℝ) * (s.r : ℝ) = (s.n : ℝ) * s.d := by
    exact_mod_cast state_edge_count_mul h
  have hr' : (s.r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold Parameters.m
  apply (div_eq_iff hr').2
  simpa [mul_comm] using hcount.symm

theorem Parameters.A_pos (s : Parameters) (hs : Feasible s)
    (h : State s.n s.r s.d) : 0 < s.A := by
  have hr : 0 < s.r := by have := hs.uniformity; omega
  have hm : 2 ≤ h.val.card := feasible_edge_count_ge_two s hs h
  rw [Parameters.A, Parameters.m_eq_state_card s h hr]
  have hrr : (0 : ℝ) < (s.r : ℝ) := by exact_mod_cast hr
  have hmm : (1 : ℝ) < (h.val.card : ℝ) := by exact_mod_cast hm
  have hminus : 0 < (h.val.card : ℝ) - 1 := by linarith
  positivity

private def edgeAtEquiv {n r : ℕ} (v : Fin n) (hr : 0 < r) :
    {e : Edge n r // v ∈ e.val} ≃
      {s : Finset (Fin n) // s ∈ Finset.powersetCard (r - 1) (Finset.univ.erase v)} where
  toFun e := ⟨e.val.val.erase v, by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro w hw
      simp only [Finset.mem_erase] at hw ⊢
      exact ⟨hw.1, Finset.mem_univ w⟩
    · rw [Finset.card_erase_of_mem e.property, e.val.property]⟩
  invFun s := by
    have hs := Finset.mem_powersetCard.mp s.property
    have hv : v ∉ s.val := by
      intro h
      exact (Finset.mem_erase.mp (hs.1 h)).1 rfl
    refine ⟨⟨insert v s.val, ?_⟩, by simp⟩
    rw [Finset.card_insert_of_not_mem hv, hs.2]
    omega
  left_inv := by
    intro e
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.insert_erase e.property
  right_inv := by
    intro s
    apply Subtype.ext
    have hs := Finset.mem_powersetCard.mp s.property
    have hv : v ∉ s.val := by
      intro h
      exact (Finset.mem_erase.mp (hs.1 h)).1 rfl
    exact Finset.erase_insert hv

theorem edge_degree_univ {n r : ℕ} (v : Fin n) (hr : 0 < r) :
    ((Finset.univ : Finset (Edge n r)).filter (fun e => v ∈ e.val)).card =
      Nat.choose (n - 1) (r - 1) := by
  classical
  letI : Fintype {s : Finset (Fin n) //
      s ∈ Finset.powersetCard (r - 1) (Finset.univ.erase v)} :=
    Finset.Subtype.fintype _
  rw [← Fintype.card_subtype (fun e : Edge n r => v ∈ e.val)]
  calc
    Fintype.card {e : Edge n r // v ∈ e.val} =
      Fintype.card {s : Finset (Fin n) //
        s ∈ Finset.powersetCard (r - 1) (Finset.univ.erase v)} :=
      Fintype.card_congr (edgeAtEquiv v hr)
    _ = (Finset.powersetCard (r - 1) (Finset.univ.erase v)).card := by
      exact Fintype.card_coe _
    _ = Nat.choose (n - 1) (r - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v)]
      simp

noncomputable def complementState {n r d : ℕ} (h : State n r d)
    (hr : 0 < r) (_hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    State n r (Nat.choose (n - 1) (r - 1) - d) := by
  classical
  refine ⟨Finset.univ \ h.val, ?_⟩
  intro v
  let P : Edge n r → Prop := fun e => v ∈ e.val
  have hfilter : ((Finset.univ \ h.val).filter P) =
      ((Finset.univ : Finset (Edge n r)).filter P) \ (h.val.filter P) := by
    ext e
    simp [P]
    tauto
  have hsub : h.val.filter P ⊆ (Finset.univ : Finset (Edge n r)).filter P := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ e, he.2⟩
  rw [hfilter, Finset.card_sdiff hsub, edge_degree_univ v hr, h.property v]

theorem state_cast_val {n r d d' : ℕ} (eq : d = d') (h : State n r d) :
    (Eq.mp (congrArg (State n r) eq) h).val = h.val := by
  cases eq
  rfl

noncomputable def complementEquiv {n r d : ℕ} (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    State n r d ≃ State n r (Nat.choose (n - 1) (r - 1) - d) where
  toFun h := complementState h hr hd
  invFun h := by
    let ch := complementState h hr (Nat.sub_le _ _)
    refine ⟨ch.val, ?_⟩
    intro v
    simpa only [Nat.sub_sub_self hd] using ch.property v
  left_inv := by
    intro h
    apply Subtype.ext
    simp [complementState, state_cast_val, Finset.sdiff_sdiff_eq_self (Finset.subset_univ h.val)]
  right_inv := by
    intro h
    apply Subtype.ext
    simp [complementState, state_cast_val, Finset.sdiff_sdiff_eq_self (Finset.subset_univ h.val)]

/-- The edge obtained by exchanging one selected vertex for another. -/
def replaceVertex {n r : ℕ} (e : Edge n r) (u v : Fin n) : Finset (Fin n) :=
  insert v (e.val.erase u)

theorem replaceVertex_card {n r : ℕ} (e : Edge n r) (u v : Fin n)
    (hu : u ∈ e.val) (hv : v ∉ e.val) : (replaceVertex e u v).card = r := by
  have hv' : v ∉ e.val.erase u := by simp [hv]
  have hr : 0 < r := by rw [← e.property]; exact Finset.card_pos.mpr ⟨u, hu⟩
  simp [replaceVertex, Finset.card_insert_of_not_mem hv',
    Finset.card_erase_of_mem hu, e.property]
  omega

theorem replaceVertex_reverse {n r : ℕ} (e : Edge n r) (u v : Fin n)
    (hu : u ∈ e.val) (hv : v ∉ e.val) :
    replaceVertex (⟨replaceVertex e u v, replaceVertex_card e u v hu hv⟩ : Edge n r) v u = e.val := by
  ext w
  simp only [replaceVertex, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hwv, hw⟩)
    · exact hu
    · rcases hw with (rfl | ⟨hwu, hwe⟩)
      · exact False.elim (hwv rfl)
      · exact hwe
  · intro hwe
    by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr ⟨by intro hwv; subst w; exact hv hwe,
        Or.inr ⟨hwu, hwe⟩⟩

/-- Deleting two old members and inserting two new nonmembers is reversed
by deleting the new pair and inserting the old pair. -/
theorem two_replace_reverse {α : Type*} [DecidableEq α]
    (H : Finset α) (e f a b : α)
    (he : e ∈ H) (hf : f ∈ H) (ha : a ∉ H) (hb : b ∉ H)
    (hef : e ≠ f) (hab : a ≠ b) :
    insert e (insert f (((insert a (insert b ((H.erase e).erase f))).erase a).erase b)) = H := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | rfl | ⟨hxb, hxa, (rfl | rfl | ⟨hxf, hxe, hxH⟩)⟩)
    · exact he
    · exact hf
    · exact False.elim (hxa rfl)
    · exact False.elim (hxb rfl)
    · exact hxH
  · intro hxH
    by_cases hxe : x = e
    · exact Or.inl hxe
    by_cases hxf : x = f
    · exact Or.inr (Or.inl hxf)
    · exact Or.inr (Or.inr ⟨by intro hxb; subst x; exact hb hxH,
        by intro hxa; subst x; exact ha hxH,
        Or.inr (Or.inr ⟨hxf, hxe, hxH⟩)⟩)

theorem two_replace_complement {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset α) (e f a b : α)
    (he : e ∈ H) (hf : f ∈ H) (ha : a ∉ H) (hb : b ∉ H) :
    insert e (insert f (((Finset.univ \ H).erase a).erase b)) =
      Finset.univ \ insert a (insert b ((H.erase e).erase f)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  by_cases hxe : x = e <;> by_cases hxf : x = f <;>
    by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp_all

theorem two_replace_filter_card {α : Type*} [DecidableEq α]
    (H : Finset α) (e f a b : α) (P : α → Prop) [DecidablePred P]
    (he : e ∈ H) (hf : f ∈ H) (ha : a ∉ H) (hb : b ∉ H)
    (hef : e ≠ f) (hab : a ≠ b)
    (hbal : (if P e then 1 else 0) + (if P f then 1 else 0) =
      (if P a then 1 else 0) + (if P b then 1 else 0)) :
    ((insert a (insert b ((H.erase e).erase f))).filter P).card =
      (H.filter P).card := by
  let g : α → ℕ := fun x => if P x then 1 else 0
  have hfa : a ∉ (H.erase e).erase f := by simp [ha]
  have hfb : b ∉ (H.erase e).erase f := by simp [hb]
  have hfab : a ∉ insert b ((H.erase e).erase f) := by simp [hab, hfa]
  have hfe : f ∈ H.erase e := by simp [hf, hef.symm]
  rw [Finset.card_filter, Finset.card_filter]
  rw [Finset.sum_insert hfab, Finset.sum_insert hfb]
  have h1 := Finset.sum_erase_add H he (f := g)
  have h2 := Finset.sum_erase_add (H.erase e) hfe (f := g)
  dsimp [g] at *
  omega

/-- An oriented pair of selected edges and vertices. Both crossed vertices
must lie outside the opposite edge; this is the paper's first acceptance test. -/
structure OrientedSwitch (n r d : ℕ) (h : State n r d) where
  first : Edge n r
  second : Edge n r
  first_mem : first ∈ h.val
  second_mem : second ∈ h.val
  distinct : first ≠ second
  u : Fin n
  v : Fin n
  u_mem : u ∈ first.val
  v_mem : v ∈ second.val
  u_out : u ∉ second.val
  v_out : v ∉ first.val

noncomputable instance orientedSwitchFintype {n r d : ℕ} (h : State n r d) :
    Fintype (OrientedSwitch n r d h) := by
  classical
  refine Fintype.ofInjective
    (fun t => (t.first, t.second, t.u, t.v)) ?_
  intro a b hab
  cases a with
  | mk e f he hf hne u v hu hv huf hve =>
    cases b with
    | mk e' f' he' hf' hne' u' v' hu' hv' huf' hve' =>
      simp only [Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl, rfl, rfl⟩
      rfl

namespace OrientedSwitch
variable {n r d : ℕ} {h : State n r d}

def newFirst (t : OrientedSwitch n r d h) : Edge n r :=
  ⟨replaceVertex t.first t.u t.v,
    replaceVertex_card t.first t.u t.v t.u_mem t.v_out⟩

def newSecond (t : OrientedSwitch n r d h) : Edge n r :=
  ⟨replaceVertex t.second t.v t.u,
    replaceVertex_card t.second t.v t.u t.v_mem t.u_out⟩

/-- The two-edge update before checking collisions and regularity. -/
def updated (t : OrientedSwitch n r d h) : Finset (Edge n r) :=
  insert t.newFirst (insert t.newSecond ((h.val.erase t.first).erase t.second))

def flip (t : OrientedSwitch n r d h) : OrientedSwitch n r d h :=
  ⟨t.second, t.first, t.second_mem, t.first_mem, t.distinct.symm,
    t.v, t.u, t.v_mem, t.u_mem, t.v_out, t.u_out⟩

@[simp] theorem flip_flip (t : OrientedSwitch n r d h) : t.flip.flip = t := by
  cases t
  rfl

@[simp] theorem flip_newFirst (t : OrientedSwitch n r d h) :
    t.flip.newFirst = t.newSecond := rfl

@[simp] theorem flip_newSecond (t : OrientedSwitch n r d h) :
    t.flip.newSecond = t.newFirst := rfl

theorem flip_updated (t : OrientedSwitch n r d h) : t.flip.updated = t.updated := by
  simp only [updated, flip_newFirst, flip_newSecond]
  ext x
  simp [flip, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem vertices_ne (t : OrientedSwitch n r d h) : t.u ≠ t.v := by
  intro huv
  exact t.u_out (huv ▸ t.v_mem)

theorem newEdges_ne (t : OrientedSwitch n r d h) : t.newFirst ≠ t.newSecond := by
  intro heq
  have hv_first : t.v ∈ t.newFirst.val := by
    simp [newFirst, replaceVertex]
  have hv_second : t.v ∉ t.newSecond.val := by
    simp [newSecond, replaceVertex, (vertices_ne t).symm]
  exact hv_second (heq ▸ hv_first)

theorem incidence_balance (t : OrientedSwitch n r d h) (w : Fin n) :
    (if w ∈ t.first.val then 1 else 0) +
      (if w ∈ t.second.val then 1 else 0) =
    (if w ∈ t.newFirst.val then 1 else 0) +
      (if w ∈ t.newSecond.val then 1 else 0) := by
  by_cases hwu : w = t.u
  · subst w
    have huv := t.vertices_ne
    simp [newFirst, newSecond, replaceVertex, t.u_mem, t.u_out,
      t.v_mem, t.v_out, huv, huv.symm]
  · by_cases hwv : w = t.v
    · subst w
      have huv := t.vertices_ne
      simp [newFirst, newSecond, replaceVertex, t.u_mem, t.u_out,
        t.v_mem, t.v_out, huv, huv.symm]
    · simp [newFirst, newSecond, replaceVertex, hwu, hwv]

/-- Collision-free exchange preserves every vertex degree. -/
def switchedState (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) : State n r d :=
  ⟨t.updated, by
    intro w
    rw [show (t.updated.filter (fun e => w ∈ e.val)).card =
        (h.val.filter (fun e => w ∈ e.val)).card from
      two_replace_filter_card h.val t.first t.second t.newFirst t.newSecond
        (fun e => w ∈ e.val) t.first_mem t.second_mem ha hb
        t.distinct t.newEdges_ne (t.incidence_balance w)]
    exact h.property w⟩

theorem newFirst_mem_updated (t : OrientedSwitch n r d h) :
    t.newFirst ∈ t.updated := by simp [updated]

theorem newSecond_mem_updated (t : OrientedSwitch n r d h) :
    t.newSecond ∈ t.updated := by simp [updated]

theorem oldFirst_not_updated (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    t.first ∉ t.updated := by
  have h1 : t.first ≠ t.newFirst := by
    intro heq; exact ha (heq ▸ t.first_mem)
  have h2 : t.first ≠ t.newSecond := by
    intro heq; exact hb (heq ▸ t.first_mem)
  simp [updated, h1, h2]

theorem oldSecond_not_updated (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    t.second ∉ t.updated := by
  have h1 : t.second ≠ t.newFirst := by
    intro heq; exact ha (heq ▸ t.second_mem)
  have h2 : t.second ≠ t.newSecond := by
    intro heq; exact hb (heq ▸ t.second_mem)
  simp [updated, h1, h2]

def reversed (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    OrientedSwitch n r d (t.switchedState ha hb) := by
  refine ⟨t.newFirst, t.newSecond, t.newFirst_mem_updated,
    t.newSecond_mem_updated, t.newEdges_ne, t.v, t.u, ?_, ?_, ?_, ?_⟩
  · simp [newFirst, replaceVertex]
  · simp [newSecond, replaceVertex]
  · simp [newSecond, replaceVertex, (t.vertices_ne).symm]
  · simp [newFirst, replaceVertex, t.vertices_ne]

@[simp] theorem reversed_newFirst (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    (t.reversed ha hb).newFirst = t.first := by
  apply Subtype.ext
  exact replaceVertex_reverse t.first t.u t.v t.u_mem t.v_out

@[simp] theorem reversed_newSecond (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    (t.reversed ha hb).newSecond = t.second := by
  apply Subtype.ext
  exact replaceVertex_reverse t.second t.v t.u t.v_mem t.u_out

theorem updated_reverse (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    insert t.first (insert t.second
      ((t.updated.erase t.newFirst).erase t.newSecond)) = h.val := by
  exact two_replace_reverse h.val t.first t.second t.newFirst t.newSecond
    t.first_mem t.second_mem ha hb t.distinct t.newEdges_ne

theorem newFirst_ne_first (t : OrientedSwitch n r d h) : t.newFirst ≠ t.first := by
  intro heq
  have hu_new : t.u ∉ t.newFirst.val := by
    simp [newFirst, replaceVertex, vertices_ne t]
  exact hu_new (heq ▸ t.u_mem)

theorem newSecond_ne_second (t : OrientedSwitch n r d h) : t.newSecond ≠ t.second := by
  intro heq
  have hv_new : t.v ∉ t.newSecond.val := by
    simp [newSecond, replaceVertex, (vertices_ne t).symm]
  exact hv_new (heq ▸ t.v_mem)

theorem reversed_updated (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    (t.reversed ha hb).updated = h.val := by
  simpa only [updated, reversed_newFirst, reversed_newSecond]
    using t.updated_reverse ha hb

theorem reversed_state (t : OrientedSwitch n r d h)
    (ha : t.newFirst ∉ h.val) (hb : t.newSecond ∉ h.val) :
    (t.reversed ha hb).switchedState
      (by simpa only [reversed_newFirst] using t.oldFirst_not_updated ha hb)
      (by simpa only [reversed_newSecond] using t.oldSecond_not_updated ha hb) = h := by
  apply Subtype.ext
  exact t.reversed_updated ha hb

@[simp] theorem newFirst_reverse (t : OrientedSwitch n r d h) :
    replaceVertex t.newFirst t.v t.u = t.first.val := by
  exact replaceVertex_reverse t.first t.u t.v t.u_mem t.v_out

@[simp] theorem newSecond_reverse (t : OrientedSwitch n r d h) :
    replaceVertex t.newSecond t.u t.v = t.second.val := by
  exact replaceVertex_reverse t.second t.v t.u t.v_mem t.u_out

end OrientedSwitch

/-- Every ordered choice of two distinct present edges and one vertex in each. -/
abbrev ValidProposal {n r d : ℕ} (h : State n r d) :=
  Σ e : h.val, Σ f : h.val.erase e.val, e.val.val × f.val.val

noncomputable instance validProposalFintype {n r d : ℕ} (h : State n r d) :
    Fintype (ValidProposal h) := by
  classical
  infer_instance

theorem validProposal_card {n r d : ℕ} (h : State n r d) :
    Fintype.card (ValidProposal h) = h.val.card * (h.val.card - 1) * r ^ 2 := by
  classical
  simp only [ValidProposal, Fintype.card_sigma, Fintype.card_prod]
  simp [Fintype.card_coe, Finset.card_erase_of_mem,
    show ∀ e : Edge n r, e.val.card = r from fun e => e.property]
  ring

theorem Parameters.A_eq_valid_card (s : Parameters) (hs : Feasible s)
    (h : State s.n s.r s.d) :
    s.A = (Fintype.card (ValidProposal h) : ℝ) := by
  have hr : 0 < s.r := by have h := hs.uniformity; omega
  have hm : 1 ≤ h.val.card := by
    have h := feasible_edge_count_ge_two s hs h
    omega
  rw [validProposal_card, Parameters.A, Parameters.m_eq_state_card s h hr]
  norm_num [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hm]
  ring

/-- A concrete accepted ordered proposal. -/
structure AcceptedSwitch {n r d : ℕ} (h : State n r d) where
  proposal : OrientedSwitch n r d h
  first_absent : proposal.newFirst ∉ h.val
  second_absent : proposal.newSecond ∉ h.val

noncomputable instance acceptedSwitchFintype {n r d : ℕ} (h : State n r d) :
    Fintype (AcceptedSwitch h) := by
  classical
  letI : Finite (AcceptedSwitch h) :=
    Finite.of_injective AcceptedSwitch.proposal (by
      intro a b hab
      cases a
      cases b
      cases hab
      rfl)
  exact Fintype.ofFinite _

namespace AcceptedSwitch
variable {n r d : ℕ} {h : State n r d}

def toValid (a : AcceptedSwitch h) : ValidProposal h := by
  let t := a.proposal
  exact ⟨⟨t.first, t.first_mem⟩,
    ⟨⟨t.second, Finset.mem_erase.mpr ⟨t.distinct.symm, t.second_mem⟩⟩,
      ⟨t.u, t.u_mem⟩, ⟨t.v, t.v_mem⟩⟩⟩

def validKey (p : ValidProposal h) : Edge n r × Edge n r × Fin n × Fin n :=
  (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)

def flip (a : AcceptedSwitch h) : AcceptedSwitch h :=
  ⟨a.proposal.flip, a.second_absent, a.first_absent⟩

@[simp] theorem flip_flip (a : AcceptedSwitch h) : a.flip.flip = a := by
  cases a
  rfl

def destination (a : AcceptedSwitch h) : State n r d :=
  a.proposal.switchedState a.first_absent a.second_absent

theorem flip_ne (a : AcceptedSwitch h) : a.flip ≠ a := by
  intro heq
  have hfirst := congrArg (fun b : AcceptedSwitch h => b.proposal.first) heq
  exact a.proposal.distinct hfirst.symm

theorem flip_destination (a : AcceptedSwitch h) :
    a.flip.destination = a.destination := by
  apply Subtype.ext
  exact a.proposal.flip_updated

def reverse (a : AcceptedSwitch h) : AcceptedSwitch a.destination :=
  ⟨a.proposal.reversed a.first_absent a.second_absent,
    by simpa only [OrientedSwitch.reversed_newFirst] using
      a.proposal.oldFirst_not_updated a.first_absent a.second_absent,
    by simpa only [OrientedSwitch.reversed_newSecond] using
      a.proposal.oldSecond_not_updated a.first_absent a.second_absent⟩

@[simp] theorem reverse_destination (a : AcceptedSwitch h) :
    a.reverse.destination = h := by
  exact a.proposal.reversed_state a.first_absent a.second_absent

def key (a : AcceptedSwitch h) : Edge n r × Edge n r × Fin n × Fin n :=
  (a.proposal.first, a.proposal.second, a.proposal.u, a.proposal.v)

theorem key_injective : Function.Injective (key (h := h)) := by
  intro a b hab
  cases a with
  | mk ta ha hb =>
    cases b with
    | mk tb ha' hb' =>
      cases ta with
      | mk e f he hf hne u v hu hv huf hve =>
        cases tb with
        | mk e' f' he' hf' hne' u' v' hu' hv' huf' hve' =>
          simp only [key, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl, rfl, rfl⟩
          rfl

theorem reverse_key_congr {d' : ℕ} {h' : State n r d'}
    (a : AcceptedSwitch h) (b : AcceptedSwitch h')
    (hkey : a.key = b.key) : a.reverse.key = b.reverse.key := by
  cases a with
  | mk ta ha hb =>
    cases b with
    | mk tb ha' hb' =>
      cases ta with
      | mk e f he hf hne u v hu hv huf hve =>
        cases tb with
        | mk e' f' he' hf' hne' u' v' hu' hv' huf' hve' =>
          simp only [key, Prod.mk.injEq] at hkey
          rcases hkey with ⟨rfl, rfl, rfl, rfl⟩
          rfl

theorem toValid_key (a : AcceptedSwitch h) : validKey a.toValid = a.key := by
  rfl

theorem toValid_injective : Function.Injective (toValid (h := h)) := by
  intro a b hab
  apply key_injective
  calc
    a.key = validKey a.toValid := (toValid_key a).symm
    _ = validKey b.toValid := congrArg validKey hab
    _ = b.key := toValid_key b

theorem accepted_card_le_valid_card :
    Fintype.card (AcceptedSwitch h) ≤ Fintype.card (ValidProposal h) := by
  exact Fintype.card_le_of_injective toValid toValid_injective

theorem key_cast {h' : State n r d} (eq : h' = h) (a : AcceptedSwitch h') :
    key (Eq.mp (congrArg AcceptedSwitch eq) a) = key a := by
  cases eq
  rfl

theorem destination_cast {h' : State n r d} (eq : h' = h)
    (a : AcceptedSwitch h') :
    (Eq.mp (congrArg AcceptedSwitch eq) a).destination = a.destination := by
  cases eq
  rfl

theorem reverse_cast_key {h' : State n r d} (eq : h' = h)
    (a : AcceptedSwitch h') :
    (Eq.mp (congrArg AcceptedSwitch eq) a).reverse.key = a.reverse.key := by
  cases eq
  rfl

def reverseBack (a : AcceptedSwitch h) : AcceptedSwitch h :=
  Eq.mp (congrArg AcceptedSwitch a.reverse_destination) a.reverse.reverse

theorem reverseBack_eq (a : AcceptedSwitch h) : a.reverseBack = a := by
  apply key_injective
  calc
    key a.reverseBack = key a.reverse.reverse :=
      key_cast a.reverse_destination a.reverse.reverse
    _ = key a := by
      change ((a.proposal.reversed a.first_absent a.second_absent).newFirst,
        (a.proposal.reversed a.first_absent a.second_absent).newSecond,
        a.proposal.u, a.proposal.v) =
        (a.proposal.first, a.proposal.second, a.proposal.u, a.proposal.v)
      simp

def complementOf {d' : ℕ} (a : AcceptedSwitch h) (h' : State n r d')
    (hcompl : h'.val = Finset.univ \ h.val) : AcceptedSwitch h' := by
  classical
  let t := a.proposal
  let rev := t.reversed a.first_absent a.second_absent
  let t' : OrientedSwitch n r d' h' :=
    ⟨t.newFirst, t.newSecond,
      by simpa [hcompl] using a.first_absent,
      by simpa [hcompl] using a.second_absent,
      t.newEdges_ne, t.v, t.u,
      rev.u_mem, rev.v_mem, rev.u_out, rev.v_out⟩
  refine ⟨t', ?_, ?_⟩
  · have heq : t'.newFirst = t.first := by
      apply Subtype.ext
      exact t.newFirst_reverse
    rw [heq, hcompl]
    simp [t.first_mem]
  · have heq : t'.newSecond = t.second := by
      apply Subtype.ext
      exact t.newSecond_reverse
    rw [heq, hcompl]
    simp [t.second_mem]

@[simp] theorem complementOf_key {d' : ℕ} (a : AcceptedSwitch h)
    (h' : State n r d') (hcompl : h'.val = Finset.univ \ h.val) :
    (a.complementOf h' hcompl).key = a.reverse.key := by
  rfl

theorem complementOf_destination_val {d' : ℕ} (a : AcceptedSwitch h)
    (h' : State n r d') (hcompl : h'.val = Finset.univ \ h.val) :
    (a.complementOf h' hcompl).destination.val =
      Finset.univ \ a.destination.val := by
  have hset := two_replace_complement h.val
    a.proposal.first a.proposal.second a.proposal.newFirst a.proposal.newSecond
    a.proposal.first_mem a.proposal.second_mem a.first_absent a.second_absent
  have heq1 : (a.complementOf h' hcompl).proposal.newFirst = a.proposal.first := by
    apply Subtype.ext
    exact a.proposal.newFirst_reverse
  have heq2 : (a.complementOf h' hcompl).proposal.newSecond = a.proposal.second := by
    apply Subtype.ext
    exact a.proposal.newSecond_reverse
  change (a.complementOf h' hcompl).proposal.updated =
    Finset.univ \ a.proposal.updated
  simp only [OrientedSwitch.updated, heq1, heq2]
  rw [hcompl]
  exact hset

def complement (a : AcceptedSwitch h) (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    AcceptedSwitch ((complementEquiv hr hd) h) := by
  classical
  let t := a.proposal
  let rev := t.reversed a.first_absent a.second_absent
  let t' : OrientedSwitch n r (Nat.choose (n - 1) (r - 1) - d)
      ((complementEquiv hr hd) h) :=
    ⟨t.newFirst, t.newSecond,
      by simpa [complementEquiv, complementState] using a.first_absent,
      by simpa [complementEquiv, complementState] using a.second_absent,
      t.newEdges_ne, t.v, t.u,
      rev.u_mem, rev.v_mem, rev.u_out, rev.v_out⟩
  refine ⟨t', ?_, ?_⟩
  · have heq : t'.newFirst = t.first := by
      apply Subtype.ext
      exact t.newFirst_reverse
    simpa [heq, complementEquiv, complementState] using t.first_mem
  · have heq : t'.newSecond = t.second := by
      apply Subtype.ext
      exact t.newSecond_reverse
    simpa [heq, complementEquiv, complementState] using t.second_mem

@[simp] theorem complement_key (a : AcceptedSwitch h) (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    (a.complement hr hd).key = a.reverse.key := by
  rfl

theorem complement_destination (a : AcceptedSwitch h) (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    (a.complement hr hd).destination =
      (complementEquiv hr hd) a.destination := by
  apply Subtype.ext
  have hset := two_replace_complement h.val
    a.proposal.first a.proposal.second a.proposal.newFirst a.proposal.newSecond
    a.proposal.first_mem a.proposal.second_mem a.first_absent a.second_absent
  change (a.complement hr hd).proposal.updated =
    Finset.univ \ a.proposal.updated
  have heq1 : (a.complement hr hd).proposal.newFirst = a.proposal.first := by
    apply Subtype.ext
    exact a.proposal.newFirst_reverse
  have heq2 : (a.complement hr hd).proposal.newSecond = a.proposal.second := by
    apply Subtype.ext
    exact a.proposal.newSecond_reverse
  simp only [OrientedSwitch.updated, heq1, heq2]
  change insert a.proposal.first
      (insert a.proposal.second
        (((Finset.univ \ h.val).erase a.proposal.newFirst).erase a.proposal.newSecond)) =
    Finset.univ \ insert a.proposal.newFirst
      (insert a.proposal.newSecond
        ((h.val.erase a.proposal.first).erase a.proposal.second))
  exact hset

def Fiber (h k : State n r d) :=
  {p : Edge n r × Edge n r × Fin n × Fin n //
    ∃ a : AcceptedSwitch h, a.key = p ∧ a.destination = k}

noncomputable instance fiberFintype (h k : State n r d) : Fintype (Fiber h k) := by
  classical
  letI : Finite (Fiber h k) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable def reverseFiber {h k : State n r d} (p : Fiber h k) : Fiber k h := by
  classical
  let a : AcceptedSwitch h := Classical.choose p.property
  have hkey : a.key = p.val := (Classical.choose_spec p.property).1
  have hdest : a.destination = k := (Classical.choose_spec p.property).2
  let b : AcceptedSwitch k := Eq.mp (congrArg AcceptedSwitch hdest) a.reverse
  refine ⟨a.reverse.key, ⟨b, ?_, ?_⟩⟩
  · exact key_cast hdest a.reverse
  · rw [destination_cast hdest a.reverse]
    exact a.reverse_destination

@[simp] theorem reverseFiber_val {h k : State n r d} (p : Fiber h k) :
    (reverseFiber p).val = (Classical.choose p.property).reverse.key := by
  rfl

theorem reverseFiber_reverseFiber {h k : State n r d} (p : Fiber h k) :
    reverseFiber (reverseFiber p) = p := by
  apply Subtype.ext
  let a : AcceptedSwitch h := Classical.choose p.property
  have ha : a.key = p.val ∧ a.destination = k := Classical.choose_spec p.property
  let q : Fiber k h := reverseFiber p
  let c : AcceptedSwitch k := Classical.choose q.property
  have hc : c.key = q.val ∧ c.destination = h := Classical.choose_spec q.property
  let b : AcceptedSwitch k := Eq.mp (congrArg AcceptedSwitch ha.2) a.reverse
  have hcb : c = b := key_injective (by
    calc
      c.key = q.val := hc.1
      _ = a.reverse.key := reverseFiber_val p
      _ = b.key := (key_cast ha.2 a.reverse).symm)
  calc
    (reverseFiber q).val = c.reverse.key := reverseFiber_val q
    _ = b.reverse.key := by rw [hcb]
    _ = a.reverse.reverse.key := reverse_cast_key ha.2 a.reverse
    _ = a.key := by
      calc
        a.reverse.reverse.key = a.reverseBack.key :=
          (key_cast a.reverse_destination a.reverse.reverse).symm
        _ = a.key := congrArg key a.reverseBack_eq
    _ = p.val := ha.1

noncomputable def complementFiber {h k : State n r d}
    (hr : 0 < r) (hd : d ≤ Nat.choose (n - 1) (r - 1))
    (p : Fiber h k) :
    Fiber ((complementEquiv hr hd) h) ((complementEquiv hr hd) k) := by
  classical
  let a : AcceptedSwitch h := Classical.choose p.property
  have hdest : a.destination = k := (Classical.choose_spec p.property).2
  let b := a.complement hr hd
  refine ⟨b.key, ⟨b, rfl, ?_⟩⟩
  rw [complement_destination, hdest]

theorem complementFiber_val {h k : State n r d} (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) (p : Fiber h k) :
    (complementFiber hr hd p).val = (reverseFiber p).val := by
  rfl

theorem complementFiber_injective {h k : State n r d} (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    Function.Injective (complementFiber hr hd (h := h) (k := k)) := by
  intro p q hpq
  have hrev : reverseFiber p = reverseFiber q := by
    apply Subtype.ext
    rw [← complementFiber_val hr hd p, ← complementFiber_val hr hd q]
    exact congrArg Subtype.val hpq
  calc
    p = reverseFiber (reverseFiber p) := (reverseFiber_reverseFiber p).symm
    _ = reverseFiber (reverseFiber q) := congrArg reverseFiber hrev
    _ = q := reverseFiber_reverseFiber q

noncomputable def fiberAsSubtype (h k : State n r d) :
    Fiber h k ≃ {a : AcceptedSwitch h // a.destination = k} where
  toFun p := ⟨Classical.choose p.property, (Classical.choose_spec p.property).2⟩
  invFun a := ⟨a.val.key, ⟨a.val, rfl, a.property⟩⟩
  left_inv := by
    intro p
    apply Subtype.ext
    exact (Classical.choose_spec p.property).1
  right_inv := by
    intro a
    apply Subtype.ext
    exact key_injective (Classical.choose_spec
      (show ∃ b : AcceptedSwitch h, b.key = a.val.key ∧ b.destination = k from
        ⟨a.val, rfl, a.property⟩)).1

theorem sum_fiber_card (h : State n r d) :
    (∑ k : State n r d, Fintype.card (Fiber h k)) =
      Fintype.card (AcceptedSwitch h) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    ((Equiv.sigmaCongrRight (fun k => fiberAsSubtype h k)).trans
      (Equiv.sigmaFiberEquiv AcceptedSwitch.destination))

noncomputable def complementFiberOf {d' : ℕ}
    {h k : State n r d} {h' k' : State n r d'}
    (hh : h'.val = Finset.univ \ h.val)
    (hk : k'.val = Finset.univ \ k.val)
    (p : Fiber h k) : Fiber h' k' := by
  classical
  let a : AcceptedSwitch h := Classical.choose p.property
  have hdest : a.destination = k := (Classical.choose_spec p.property).2
  let b := a.complementOf h' hh
  refine ⟨b.key, ⟨b, rfl, ?_⟩⟩
  apply Subtype.ext
  calc
    b.destination.val = Finset.univ \ a.destination.val :=
      complementOf_destination_val a h' hh
    _ = Finset.univ \ k.val := by rw [hdest]
    _ = k'.val := hk.symm

@[simp] theorem complementFiberOf_val {d' : ℕ}
    {h k : State n r d} {h' k' : State n r d'}
    (hh : h'.val = Finset.univ \ h.val)
    (hk : k'.val = Finset.univ \ k.val)
    (p : Fiber h k) :
    (complementFiberOf hh hk p).val =
      (Classical.choose p.property).reverse.key := by
  rfl

theorem complementFiberOf_involutive {d' : ℕ}
    {h k : State n r d} {h' k' : State n r d'}
    (hh : h'.val = Finset.univ \ h.val)
    (hk : k'.val = Finset.univ \ k.val)
    (hh' : h.val = Finset.univ \ h'.val)
    (hk' : k.val = Finset.univ \ k'.val)
    (p : Fiber h k) :
    complementFiberOf hh' hk' (complementFiberOf hh hk p) = p := by
  apply Subtype.ext
  let a : AcceptedSwitch h := Classical.choose p.property
  have ha : a.key = p.val := (Classical.choose_spec p.property).1
  let q : Fiber h' k' := complementFiberOf hh hk p
  let b : AcceptedSwitch h' := Classical.choose q.property
  have hb : b.key = q.val := (Classical.choose_spec q.property).1
  let c : AcceptedSwitch h' := a.complementOf h' hh
  have hbc : b = c := key_injective (by
    calc
      b.key = q.val := hb
      _ = c.key := rfl)
  calc
    (complementFiberOf hh' hk' q).val = b.reverse.key :=
      complementFiberOf_val hh' hk' q
    _ = c.reverse.key := by rw [hbc]
    _ = a.reverse.reverse.key :=
      reverse_key_congr c a.reverse (a.complementOf_key h' hh)
    _ = a.key := by
      calc
        a.reverse.reverse.key = a.reverseBack.key :=
          (key_cast a.reverse_destination a.reverse.reverse).symm
        _ = a.key := congrArg key a.reverseBack_eq
    _ = p.val := ha

noncomputable def complementFiberEquiv {d' : ℕ}
    {h k : State n r d} {h' k' : State n r d'}
    (hh : h'.val = Finset.univ \ h.val)
    (hk : k'.val = Finset.univ \ k.val) : Fiber h k ≃ Fiber h' k' := by
  have hh' : h.val = Finset.univ \ h'.val := by
    rw [hh]
    exact (Finset.sdiff_sdiff_eq_self (Finset.subset_univ h.val)).symm
  have hk' : k.val = Finset.univ \ k'.val := by
    rw [hk]
    exact (Finset.sdiff_sdiff_eq_self (Finset.subset_univ k.val)).symm
  exact ⟨complementFiberOf hh hk, complementFiberOf hh' hk',
    complementFiberOf_involutive hh hk hh' hk',
    complementFiberOf_involutive hh' hk' hh hk⟩

noncomputable def fiberEquiv (h k : State n r d) : Fiber h k ≃ Fiber k h where
  toFun := reverseFiber
  invFun := reverseFiber
  left_inv := reverseFiber_reverseFiber
  right_inv := reverseFiber_reverseFiber

end AcceptedSwitch

/-- An ordered encoding of a proposal. Every unordered proposal has two
encodings, so its per-encoding probability is half the paper's `1/A`. -/
abbrev OrderedProposal (n r : ℕ) := Edge n r × Edge n r × Fin n × Fin n

/-- The accepted-proposal representation of the concrete switch. -/
noncomputable def acceptedMove {n r d : ℕ}
    (h : State n r d) (p : OrderedProposal n r) : Option (State n r d) := by
  classical
  by_cases hp : ∃ a : AcceptedSwitch h, a.key = p
  · exact some (Classical.choose hp).destination
  · exact none

theorem acceptedMove_eq_some_iff {n r d : ℕ}
    (h k : State n r d) (p : OrderedProposal n r) :
    acceptedMove h p = some k ↔
      ∃ a : AcceptedSwitch h, a.key = p ∧ a.destination = k := by
  classical
  unfold acceptedMove
  split_ifs with hp
  · constructor
    · intro heq
      have hk : (Classical.choose hp).destination = k := by
        simpa using heq
      exact ⟨Classical.choose hp, Classical.choose_spec hp, hk⟩
    · rintro ⟨a, ha, hk⟩
      have hkey : a = Classical.choose hp :=
        AcceptedSwitch.key_injective (ha.trans (Classical.choose_spec hp).symm)
      simpa [← hkey] using hk
  · constructor
    · intro heq
      cases heq
    · rintro ⟨a, ha, _⟩
      exact False.elim (hp ⟨a, ha⟩)

noncomputable section
variable {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]

/-- Number of proposals from `x` accepted with destination `y`. -/
def proposalCount (move : Ω → T → Option Ω) (x y : Ω) : ℕ :=
  (Finset.univ.filter fun t => move x t = some y).card

/-- Lazy proposal kernel; rejections contribute to the diagonal. -/
def proposalKernel (move : Ω → T → Option Ω) (rate : ℝ) : Kernel Ω :=
  fun x y => if x = y then
    1 - rate * ∑ z ∈ Finset.univ.erase x, (proposalCount move x z : ℝ)
  else rate * proposalCount move x y

@[simp] theorem proposalKernel_offdiag (move : Ω → T → Option Ω)
    (rate : ℝ) {x y : Ω} (h : x ≠ y) :
    proposalKernel move rate x y = rate * proposalCount move x y := by
  simp [proposalKernel, h]

@[simp] theorem proposalKernel_diag (move : Ω → T → Option Ω)
    (rate : ℝ) (x : Ω) :
    proposalKernel move rate x x =
      1 - rate * ∑ z ∈ Finset.univ.erase x, (proposalCount move x z : ℝ) := by
  simp [proposalKernel]

theorem proposalKernel_row_sum (move : Ω → T → Option Ω)
    (rate : ℝ) (x : Ω) : ∑ y, proposalKernel move rate x y = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  simp only [proposalKernel_diag]
  have h : ∑ y ∈ Finset.univ.erase x, proposalKernel move rate x y =
      rate * ∑ y ∈ Finset.univ.erase x, (proposalCount move x y : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact proposalKernel_offdiag move rate (Finset.ne_of_mem_erase hy).symm
  rw [h]
  ring

theorem acceptedProposalCount_eq_fiber_card {n r d : ℕ}
    (h k : State n r d) :
    proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k =
      Fintype.card (AcceptedSwitch.Fiber h k) := by
  classical
  unfold proposalCount
  rw [← Fintype.card_subtype (fun p : OrderedProposal n r => acceptedMove h p = some k)]
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight (fun p => acceptedMove_eq_some_iff h k p))

theorem acceptedProposalCount_symmetric {n r d : ℕ} (h k : State n r d) :
    proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k =
    proposalCount (acceptedMove (n := n) (r := r) (d := d)) k h := by
  rw [acceptedProposalCount_eq_fiber_card, acceptedProposalCount_eq_fiber_card]
  exact Fintype.card_congr (AcceptedSwitch.fiberEquiv h k)

theorem acceptedProposalCount_complement {n r d : ℕ}
    (h k : State n r d) (hr : 0 < r)
    (hd : d ≤ Nat.choose (n - 1) (r - 1)) :
    proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k =
    proposalCount (acceptedMove (n := n) (r := r)
      (d := Nat.choose (n - 1) (r - 1) - d))
      ((complementEquiv hr hd) h) ((complementEquiv hr hd) k) := by
  rw [acceptedProposalCount_eq_fiber_card, acceptedProposalCount_eq_fiber_card]
  exact Fintype.card_congr
    (AcceptedSwitch.complementFiberEquiv
      (h := h) (k := k) (h' := (complementEquiv hr hd) h)
      (k' := (complementEquiv hr hd) k) rfl rfl)

theorem accepted_offdiag_le_valid {n r d : ℕ} (h : State n r d) :
    (∑ k ∈ Finset.univ.erase h,
      proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k) ≤
      h.val.card * (h.val.card - 1) * r ^ 2 := by
  have htot : (∑ k : State n r d,
      proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k) =
      Fintype.card (AcceptedSwitch h) := by
    simp_rw [acceptedProposalCount_eq_fiber_card]
    exact AcceptedSwitch.sum_fiber_card h
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (State n r d))
    (Finset.mem_univ h)
    (f := fun k => proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k)
  have hbound := AcceptedSwitch.accepted_card_le_valid_card (h := h)
  rw [validProposal_card] at hbound
  rw [htot] at hsplit
  change (∑ k ∈ Finset.univ.erase h,
      proposalCount (acceptedMove (n := n) (r := r) (d := d)) h k) +
      proposalCount (acceptedMove (n := n) (r := r) (d := d)) h h =
      Fintype.card (AcceptedSwitch h) at hsplit
  omega

theorem proposalKernel_symmetric (move : Ω → T → Option Ω)
    (rate : ℝ) (hcount : ∀ x y, proposalCount move x y = proposalCount move y x) :
    IsReversibleUniform (proposalKernel move rate) := by
  intro x y
  by_cases h : x = y
  · subst y; rfl
  · rw [proposalKernel_offdiag move rate h,
        proposalKernel_offdiag move rate (Ne.symm h), hcount]
noncomputable def switchKernel {n r d : ℕ} (rate : ℝ) :
    Kernel (State n r d) :=
  proposalKernel (acceptedMove (n := n) (r := r) (d := d)) rate

theorem switchKernel_reversible {n r d : ℕ} (rate : ℝ) :
    IsReversibleUniform (switchKernel (n := n) (r := r) (d := d) rate) := by
  exact proposalKernel_symmetric
    (acceptedMove (n := n) (r := r) (d := d)) rate
    acceptedProposalCount_symmetric

/-- A row-stochastic kernel acts by its off-diagonal differences. -/
theorem laplacian_eq_sum_differences (P : Kernel Ω)
    (hrow : ∀ x, ∑ y, P x y = 1) (A : ℝ) (f : Observable Ω) (x : Ω) :
    laplacian A P f x = A * ∑ y, P x y * (f x - f y) := by
  have hs : ∑ y, P x y * (f x - f y) =
      f x - ∑ y, P x y * f y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hrow]
    ring
  rw [hs]
  rfl

/-- Off-diagonal proposal multiplicities determine the scaled Laplacian.
This applies in particular to the complement bijection once its concrete
proposal-fiber correspondence is established. -/
theorem scaled_laplacian_transfer
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    (P : Kernel Ω) (Q : Kernel Ω') (c : Ω ≃ Ω') (A B : ℝ)
    (hP : ∀ x, ∑ y, P x y = 1)
    (hQ : ∀ x, ∑ y, Q x y = 1)
    (hoff : ∀ x y, x ≠ y → A * P x y = B * Q (c x) (c y))
    (f : Observable Ω') (x : Ω) :
    laplacian A P (f ∘ c) x = laplacian B Q f (c x) := by
  rw [laplacian_eq_sum_differences P hP,
      laplacian_eq_sum_differences Q hQ]
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    ∑ y, A * (P x y * (f (c x) - f (c y))) =
      ∑ y, B * (Q (c x) (c y) * (f (c x) - f (c y))) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : x = y
        · subst y; simp
        · rw [← mul_assoc, hoff x y h, mul_assoc]
    _ = ∑ z, B * (Q (c x) z * (f (c x) - f z)) := by
      exact Equiv.sum_comp c (fun z => B * (Q (c x) z * (f (c x) - f z)))

/-- Proposal-fiber bijections give the exact clock change, including
all repeated destinations and the diagonal determined by row sums. -/
theorem proposalKernel_scaled_transfer
    {Ω' T' : Type*} [Fintype Ω'] [Fintype T'] [DecidableEq Ω']
    (move : Ω → T → Option Ω) (move' : Ω' → T' → Option Ω')
    (c : Ω ≃ Ω') (A B rate rate' : ℝ)
    (hr : A * rate = B * rate')
    (hc : ∀ x y, x ≠ y →
      proposalCount move x y = proposalCount move' (c x) (c y))
    (f : Observable Ω') (x : Ω) :
    laplacian A (proposalKernel move rate) (f ∘ c) x =
      laplacian B (proposalKernel move' rate') f (c x) := by
  apply scaled_laplacian_transfer
    (proposalKernel move rate) (proposalKernel move' rate') c A B
    (proposalKernel_row_sum move rate) (proposalKernel_row_sum move' rate')
  · intro a b hab
    rw [proposalKernel_offdiag move rate hab,
      proposalKernel_offdiag move' rate' (c.injective.ne hab)]
    rw [← mul_assoc, ← mul_assoc, hr, hc a b hab]

noncomputable def paperKernel (s : Parameters) : Kernel (State s.n s.r s.d) :=
  switchKernel (n := s.n) (r := s.r) (d := s.d) (1 / (2 * s.A))

theorem paperKernel_reversible (s : Parameters) :
    IsReversibleUniform (paperKernel s) := by
  exact switchKernel_reversible (1 / (2 * s.A))

theorem Parameters.complement_A_eq_k (s : Parameters)
    (hq : s.q = s.D - s.d) :
    ({n := s.n, r := s.r, d := s.D - s.d} : Parameters).A =
      (s.r : ℝ) ^ 2 * s.k * (s.k - 1) := by
  have hm : ({n := s.n, r := s.r, d := s.D - s.d} : Parameters).m = s.k := by
    simp [Parameters.m, Parameters.k, Parameters.N, hq]
  rw [Parameters.A, hm]

theorem Parameters.A_eq_k_of_sparse (s : Parameters)
    (h : s.d ≤ s.D - s.d) :
    s.A = (s.r : ℝ) ^ 2 * s.k * (s.k - 1) := by
  have hq : s.q = s.d := Nat.min_eq_left h
  have hm : s.m = s.k := by
    simp [Parameters.m, Parameters.k, Parameters.N, hq]
  rw [Parameters.A, hm]

theorem Parameters.q_eq_complement_of_dense (s : Parameters)
    (h : s.D - s.d ≤ s.d) : s.q = s.D - s.d :=
  Nat.min_eq_right h

theorem paperKernel_diagonal_ge_half (s : Parameters) (hs : Feasible s)
    (h : State s.n s.r s.d) : (1 / 2 : ℝ) ≤ paperKernel s h h := by
  have hApos := Parameters.A_pos s hs h
  have hNat := accepted_offdiag_le_valid h
  have hReal : (∑ k ∈ Finset.univ.erase h,
      (proposalCount (acceptedMove (n := s.n) (r := s.r) (d := s.d)) h k : ℝ)) ≤
      s.A := by
    rw [Parameters.A_eq_valid_card s hs h]
    rw [validProposal_card]
    exact_mod_cast hNat
  change (1 / 2 : ℝ) ≤
    proposalKernel (acceptedMove (n := s.n) (r := s.r) (d := s.d))
      (1 / (2 * s.A)) h h
  rw [proposalKernel_diag]
  have hrate : 0 ≤ (1 / (2 * s.A) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hReal hrate
  have hclock : (1 / (2 * s.A)) * s.A = (1 / 2 : ℝ) := by
    field_simp
    ring
  linarith

theorem paperKernel_isMarkov (s : Parameters) (hs : Feasible s) :
    IsMarkov (paperKernel s) := by
  constructor
  · intro h k
    by_cases heq : h = k
    · subst k
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (paperKernel_diagonal_ge_half s hs h)
    · change 0 ≤ proposalKernel (acceptedMove (n := s.n) (r := s.r) (d := s.d))
        (1 / (2 * s.A)) h k
      rw [proposalKernel_offdiag _ _ heq]
      have hApos := Parameters.A_pos s hs h
      positivity
  · intro h
    exact proposalKernel_row_sum _ _ h

/-- Exact complement clock identity for the concrete accepted switch fibers. -/
theorem complement_laplacian (s : Parameters) (hs : Feasible s)
    (f : Observable (State s.n s.r (s.D - s.d)))
    (x : State s.n s.r s.d) :
    laplacian s.A (paperKernel s)
        (f ∘ complementEquiv (by have h := hs.uniformity; omega)
          hs.degree_bound) x =
      laplacian ({n := s.n, r := s.r, d := s.D - s.d} : Parameters).A
        (paperKernel {n := s.n, r := s.r, d := s.D - s.d})
        f ((complementEquiv (by have h := hs.uniformity; omega)
          hs.degree_bound) x) := by
  let s' : Parameters := ⟨s.n, s.r, s.D - s.d⟩
  have hr : 0 < s.r := by have h := hs.uniformity; omega
  let c := complementEquiv hr hs.degree_bound
  have hs' : Feasible s' := by
    refine ⟨hs.uniformity, ?_, ?_⟩
    · dsimp [s', Parameters.D]
      exact Nat.sub_le _ _
    · obtain ⟨a, b, hab⟩ := hs.two_states
      exact ⟨c a, c b, c.injective.ne hab⟩
  obtain ⟨x₀, _, _⟩ := hs.two_states
  have hA : s.A ≠ 0 := ne_of_gt (Parameters.A_pos s hs x₀)
  have hB : s'.A ≠ 0 := ne_of_gt (Parameters.A_pos s' hs' (c x₀))
  have hrate : s.A * (1 / (2 * s.A)) = s'.A * (1 / (2 * s'.A)) := by
    field_simp
    ring
  change laplacian s.A (proposalKernel (acceptedMove (n := s.n) (r := s.r)
      (d := s.d)) (1 / (2 * s.A))) (f ∘ c) x =
    laplacian s'.A (proposalKernel (acceptedMove (n := s.n) (r := s.r)
      (d := s.D - s.d)) (1 / (2 * s'.A))) f (c x)
  exact proposalKernel_scaled_transfer
    (acceptedMove (n := s.n) (r := s.r) (d := s.d))
    (acceptedMove (n := s.n) (r := s.r) (d := s.D - s.d))
    c s.A s'.A (1 / (2 * s.A)) (1 / (2 * s'.A)) hrate
    (by intro a b _; exact acceptedProposalCount_complement a b hr hs.degree_bound)
    f x

theorem complement_laplacian_k (s : Parameters) (hs : Feasible s)
    (hq : s.q = s.D - s.d)
    (f : Observable (State s.n s.r (s.D - s.d)))
    (x : State s.n s.r s.d) :
    laplacian s.A (paperKernel s)
        (f ∘ complementEquiv (by have h := hs.uniformity; omega)
          hs.degree_bound) x =
      laplacian ((s.r : ℝ) ^ 2 * s.k * (s.k - 1))
        (paperKernel {n := s.n, r := s.r, d := s.D - s.d})
        f ((complementEquiv (by have h := hs.uniformity; omega)
          hs.degree_bound) x) := by
  rw [← Parameters.complement_A_eq_k s hq]
  exact complement_laplacian s hs f x

end
end RHM
