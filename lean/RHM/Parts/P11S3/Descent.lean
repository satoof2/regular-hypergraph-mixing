import RHM.Parts.P11S3
import RHM.Parts.P11S2

namespace RHM

open Finset

/-- Edges containing `i` and avoiding `j`. -/
def onlyEdges {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i j : α) :
    Finset (Finset α) := F.filter (fun e => i ∈ e ∧ j ∉ e)

/-- Edges containing both vertices. -/
def commonEdges {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i j : α) :
    Finset (Finset α) := F.filter (fun e => i ∈ e ∧ j ∈ e)

private theorem degree_partition {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (i j : α) :
    (F.filter (fun e => i ∈ e)).card =
      (onlyEdges F i j).card + (commonEdges F i j).card := by
  classical
  rw [onlyEdges, commonEdges]
  rw [← filter_filter, ← filter_filter]
  simpa only [and_comm, and_assoc] using
    ((filter_card_add_filter_neg_card_eq_card (s := F.filter (fun e => i ∈ e))
      (fun e => j ∈ e)).symm.trans (by ac_rfl))

private theorem swap_inj {α : Type*} [DecidableEq α] (i j : α) :
    Set.InjOn (fun e : Finset α => insert j (erase e i))
      {e | i ∈ e ∧ j ∉ e} := by
  intro a ha b hb hab
  have hai : i ∈ a := ha.1
  have hbi : i ∈ b := hb.1
  have haj : j ∉ a := ha.2
  have hbj : j ∉ b := hb.2
  have hne : i ≠ j := by
    intro he
    exact haj (he ▸ hai)
  have heq : erase a i = erase b i := by
    have := congrArg (erase · j) hab
    simpa [Finset.erase_insert (show j ∉ erase a i from by simp [haj]),
      Finset.erase_insert (show j ∉ erase b i from by simp [hbj])] using this
  calc
    a = insert i (erase a i) := (Finset.insert_erase hai).symm
    _ = insert i (erase b i) := by rw [heq]
    _ = b := Finset.insert_erase hbi

/-- A vertex of larger degree has a residual edge absent after replacement. -/
theorem residual_of_degree_gt {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (i j : α)
    (hdeg : (F.filter (fun e => j ∈ e)).card <
      (F.filter (fun e => i ∈ e)).card) :
    ∃ e ∈ F, i ∈ e ∧ j ∉ e ∧ insert j (erase e i) ∉ F := by
  classical
  have hc : (onlyEdges F j i).card < (onlyEdges F i j).card := by
    rw [degree_partition F i j, degree_partition F j i] at hdeg
    have hcomm : commonEdges F i j = commonEdges F j i := by
      ext e; simp [commonEdges, and_comm]
    rw [hcomm] at hdeg
    omega
  by_contra hn
  push_neg at hn
  have hmap : ∀ e ∈ onlyEdges F i j,
      insert j (erase e i) ∈ onlyEdges F j i := by
    intro e he
    have hef : e ∈ F := (mem_filter.mp he).1
    have hei : i ∈ e := (mem_filter.mp he).2.1
    have hej : j ∉ e := (mem_filter.mp he).2.2
    have hij : i ≠ j := by intro h; exact hej (h ▸ hei)
    have hmem : insert j (erase e i) ∈ F := hn e hef hei hej
    simp [onlyEdges, hmem, hij, hei]
  have hle := Finset.card_le_card_of_injOn
    (fun e : Finset α => insert j (erase e i)) hmap
    (by
      intro a ha b hb hab
      apply swap_inj i j
      · exact (mem_filter.mp ha).2
      · exact (mem_filter.mp hb).2
      · exact hab)
  omega

/-- Equal total allocations force a deficit whenever one coordinate is excessive. -/
theorem deficit_of_excess {α : Type*} [Fintype α]
    (c a : α → ℕ) (hsum : ∑ v, c v = ∑ v, a v)
    {i : α} (hi : a i < c i) : ∃ j, c j < a j := by
  classical
  by_contra hn
  push_neg at hn
  have hle : ∑ v, a v ≤ ∑ v, c v := Finset.sum_le_sum (by
    intro v _
    exact hn v)
  have hlt : ∑ v, a v < ∑ v, c v := Finset.sum_lt_sum (by
    intro v _
    exact hn v) ⟨i, Finset.mem_univ _, hi⟩
  omega

/-- A positive sum of coordinate excesses supplies an excessive coordinate. -/
theorem excess_vertex_of_pos {α : Type*} [Fintype α]
    (c a : α → ℕ) (hp : 0 < ∑ v, (c v - a v)) :
    ∃ i, a i < c i := by
  classical
  by_contra hn
  push_neg at hn
  have hz : (∑ v, (c v - a v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact Nat.sub_eq_zero_of_le (hn v)
  omega

/-- The two coordinates selected from a positive excess and equal totals. -/
theorem excess_deficit_vertices {α : Type*} [Fintype α]
    (c a : α → ℕ) (hsum : ∑ v, c v = ∑ v, a v)
    (hp : 0 < ∑ v, (c v - a v)) :
    ∃ i j, a i < c i ∧ c j < a j ∧ i ≠ j := by
  obtain ⟨i, hi⟩ := excess_vertex_of_pos c a hp
  obtain ⟨j, hj⟩ := deficit_of_excess c a hsum hi
  refine ⟨i, j, hi, hj, ?_⟩
  intro he
  subst j
  omega

/-- Width-one allocations orient the two residual selections. -/
theorem residual_degree_directions
    {ci cj ai aj bi bj di dj : ℕ}
    (hci : ai < ci) (hcj : cj < aj)
    (ha : aj ≤ ai + 1) (hb : bi ≤ bj + 1)
    (hdi : di = ai + bi) (hdj : dj = aj + bj)
    (hciBound : ci ≤ di) (hcjBound : cj ≤ dj) :
    cj < ci ∧ di - ci < dj - cj := by
  constructor <;> omega

private theorem edge_family_degree_image {n r : ℕ}
    (F : Finset (Edge n r)) (v : Fin n) :
    (((F.image Subtype.val).filter (fun e => v ∈ e)).card) =
      (F.filter (fun e => v ∈ e.val)).card := by
  classical
  have heq : (F.image Subtype.val).filter (fun e => v ∈ e) =
      (F.filter (fun e => v ∈ e.val)).image Subtype.val := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      exact ⟨a, ⟨ha, hv⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hv⟩
  rw [heq, Finset.card_image_iff.mpr (by
    intro a _ b _ hab
    exact Subtype.ext hab)]

/-- The residual lemma for a uniform edge family, expressed using its edge type. -/
theorem uniform_family_residual {n r : ℕ} (F : Finset (Edge n r))
    (i j : Fin n)
    (hdeg : (F.filter (fun e => j ∈ e.val)).card <
      (F.filter (fun e => i ∈ e.val)).card) :
    ∃ (e : Edge n r) (he : e ∈ F) (hi : i ∈ e.val) (hj : j ∉ e.val),
      (⟨insert j (e.val.erase i),
        replaceVertex_card e i j hi hj⟩ : Edge n r) ∉ F := by
  classical
  have hd : (((F.image Subtype.val).filter (fun e => j ∈ e)).card) <
      (((F.image Subtype.val).filter (fun e => i ∈ e)).card) := by
    simpa only [edge_family_degree_image] using hdeg
  obtain ⟨E, hE, hi, hj, hnew⟩ := residual_of_degree_gt (F.image Subtype.val) i j hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
  refine ⟨e, he, hi, hj, ?_⟩
  intro hmem
  exact hnew (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)

/-- Oppositely directed residual edges give a legal parent switch. -/
theorem splitSwitch_of_split_degree_gt {n r d : ℕ}
    (h : State n r d) (x i j : Fin n)
    (hxi : x ≠ i) (hxj : x ≠ j)
    (hlink : ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => j ∈ e.val)).card <
      ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => i ∈ e.val)).card)
    (havoid : ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => i ∈ e.val)).card <
      ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => j ∈ e.val)).card) :
    ∃ a : AcceptedSwitch h, a.proposal.u = i ∧ a.proposal.v = j ∧
      x ∈ a.proposal.first.val ∧ x ∉ a.proposal.second.val := by
  classical
  obtain ⟨e, heL, hei, hej, heNew⟩ :=
    uniform_family_residual (h.val.filter (fun e => x ∈ e.val)) i j hlink
  obtain ⟨f, hfV, hfj, hfi, hfNew⟩ :=
    uniform_family_residual (h.val.filter (fun e => x ∉ e.val)) j i havoid
  have he : e ∈ h.val := (Finset.mem_filter.mp heL).1
  have hxE : x ∈ e.val := (Finset.mem_filter.mp heL).2
  have hf : f ∈ h.val := (Finset.mem_filter.mp hfV).1
  have hxF : x ∉ f.val := (Finset.mem_filter.mp hfV).2
  have hef : e ≠ f := by
    intro heq
    subst f
    exact hxF hxE
  let t : OrientedSwitch n r d h :=
    ⟨e, f, he, hf, hef, i, j, hei, hfj, hfi, hej⟩
  have hxNewE : x ∈ t.newFirst.val := by
    simp [t, OrientedSwitch.newFirst, replaceVertex, hxi, hxj, hxE]
  have hxNewF : x ∉ t.newSecond.val := by
    simp [t, OrientedSwitch.newSecond, replaceVertex, hxi, hxF]
  have hne : t.newFirst ∉ h.val := by
    intro hm
    apply heNew
    exact Finset.mem_filter.mpr ⟨hm, hxNewE⟩
  have hnf : t.newSecond ∉ h.val := by
    intro hm
    apply hfNew
    exact Finset.mem_filter.mpr ⟨hm, hxNewF⟩
  exact ⟨⟨t, hne, hnf⟩, rfl, rfl, hxE, hxF⟩

/-- Oppositely directed residual edges give a legal parent switch. -/
theorem acceptedSwitch_of_split_degree_gt {n r d : ℕ}
    (h : State n r d) (x i j : Fin n)
    (hxi : x ≠ i) (hxj : x ≠ j)
    (hlink : ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => j ∈ e.val)).card <
      ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => i ∈ e.val)).card)
    (havoid : ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => i ∈ e.val)).card <
      ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => j ∈ e.val)).card) :
    ∃ a : AcceptedSwitch h, a.proposal.u = i ∧ a.proposal.v = j := by
  obtain ⟨a, hu, hv, _⟩ := splitSwitch_of_split_degree_gt h x i j hxi hxj hlink havoid
  exact ⟨a, hu, hv⟩

private theorem two_replace_filter_balance {α : Type*} [DecidableEq α]
    (H : Finset α) (e f a b : α) (P : α → Prop) [DecidablePred P]
    (he : e ∈ H) (hf : f ∈ H) (ha : a ∉ H) (hb : b ∉ H)
    (hef : e ≠ f) (hab : a ≠ b) :
    ((insert a (insert b ((H.erase e).erase f))).filter P).card +
        (if P e then 1 else 0) + (if P f then 1 else 0) =
      (H.filter P).card + (if P a then 1 else 0) +
        (if P b then 1 else 0) := by
  classical
  let g : α → ℕ := fun z => if P z then 1 else 0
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

/-- The link degree balance for one accepted switch crossing the split. -/
theorem linkDegree_switch_balance {n r d : ℕ} {h : State n r d}
    (a : AcceptedSwitch h) (x : Fin n)
    (hxFirst : x ∈ a.proposal.first.val)
    (hxSecond : x ∉ a.proposal.second.val)
    (hxu : x ≠ a.proposal.u) (hxv : x ≠ a.proposal.v)
    (w : Fin n) :
    linkDegree x w a.destination +
        (if w = a.proposal.u then 1 else 0) =
      linkDegree x w h + (if w = a.proposal.v then 1 else 0) := by
  classical
  let t := a.proposal
  have hbal := two_replace_filter_balance h.val t.first t.second t.newFirst
    t.newSecond (fun e : Edge n r => x ∈ e.val ∧ w ∈ e.val)
    t.first_mem t.second_mem a.first_absent a.second_absent t.distinct t.newEdges_ne
  have hxNewFirst : x ∈ t.newFirst.val := by
    simp [t, OrientedSwitch.newFirst, replaceVertex, hxu, hxFirst]
  have hxNewSecond : x ∉ t.newSecond.val := by
    simp [t, OrientedSwitch.newSecond, replaceVertex, hxu, hxSecond]
  change x ∈ t.first.val at hxFirst
  change x ∉ t.second.val at hxSecond
  simp only [hxFirst, hxSecond, hxNewFirst, hxNewSecond, true_and,
    false_and, if_false, add_zero] at hbal
  change linkDegree x w a.destination + (if w ∈ t.first.val then 1 else 0) =
    linkDegree x w h + (if w ∈ t.newFirst.val then 1 else 0) at hbal
  change linkDegree x w a.destination + (if w = t.u then 1 else 0) =
    linkDegree x w h + (if w = t.v then 1 else 0)
  by_cases hu : w = t.u
  · simpa [hu, OrientedSwitch.newFirst, replaceVertex, t.vertices_ne, t.u_mem] using hbal
  by_cases hv : w = t.v
  · simpa [hv, OrientedSwitch.newFirst, replaceVertex, t.vertices_ne.symm, t.v_out] using hbal
  simpa [hu, hv, OrientedSwitch.newFirst, replaceVertex] using hbal

/-- Moving one link incidence from an excessive coordinate to a deficient one
    decreases the positive excess by exactly one. -/
theorem excess_sum_drop {α : Type*} [Fintype α] [DecidableEq α]
    (c c' target : α → ℕ) (i j : α) (hij : i ≠ j)
    (hi : target i < c i) (hj : c j < target j)
    (hmove : ∀ w, c' w + (if w = i then 1 else 0) =
      c w + (if w = j then 1 else 0)) :
    (∑ w, (c' w - target w)) + 1 = ∑ w, (c w - target w) := by
  classical
  have hpoint (w : α) : (c' w - target w) + (if w = i then 1 else 0) =
      c w - target w := by
    by_cases hwi : w = i
    · subst w
      have h := hmove i
      simp [hij] at h
      simp [hij]
      omega
    by_cases hwj : w = j
    · subst w
      have h := hmove j
      simp [hij.symm] at h
      simp [hij.symm]
      omega
    have h := hmove w
    simp [hwi, hwj] at h ⊢
    omega
  have hs : (∑ w, ((c' w - target w) + (if w = i then 1 else 0))) =
      ∑ w, (c w - target w) := Finset.sum_congr rfl (fun w _ => hpoint w)
  have hone : (∑ w : α, if w = i then 1 else 0) = 1 := by simp
  rw [Finset.sum_add_distrib, hone] at hs
  exact hs

/-- A concrete accepted switch decreases the existing full-vertex `linkExcess`. -/
theorem descendingSwitch_of_split_degree_gt {n r d : ℕ}
    (h : State n r d) (x i j : Fin n) (target : Fin n → ℕ)
    (hxi : x ≠ i) (hxj : x ≠ j)
    (hi : target i < linkDegree x i h)
    (hj : linkDegree x j h < target j)
    (hlink : ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => j ∈ e.val)).card <
      ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => i ∈ e.val)).card)
    (havoid : ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => i ∈ e.val)).card <
      ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => j ∈ e.val)).card) :
    ∃ a : AcceptedSwitch h,
      linkExcess x target a.destination + 1 = linkExcess x target h := by
  obtain ⟨a, hu, hv, hxFirst, hxSecond⟩ :=
    splitSwitch_of_split_degree_gt h x i j hxi hxj hlink havoid
  have hij : i ≠ j := by
    intro heq
    have hj' : linkDegree x i h < target i := by simpa only [← heq] using hj
    exact (Nat.lt_asymm hi) hj'
  have hmove (w : Fin n) :
      linkDegree x w a.destination + (if w = i then 1 else 0) =
      linkDegree x w h + (if w = j then 1 else 0) := by
    simpa only [hu, hv] using
      linkDegree_switch_balance a x hxFirst hxSecond
        (hu ▸ hxi) (hv ▸ hxj) w
  refine ⟨a, ?_⟩
  exact excess_sum_drop (linkDegree x · h) (linkDegree x · a.destination)
    target i j hij hi hj hmove

private theorem link_split_degree {n r d : ℕ} (h : State n r d)
    (x w : Fin n) :
    ((h.val.filter (fun e => x ∈ e.val)).filter
      (fun e => w ∈ e.val)).card = linkDegree x w h := by
  classical
  simp [linkDegree, Finset.filter_filter, and_comm]

private theorem avoid_split_degree {n r d : ℕ} (h : State n r d)
    (x w : Fin n) :
    ((h.val.filter (fun e => x ∉ e.val)).filter
      (fun e => w ∈ e.val)).card = d - linkDegree x w h := by
  classical
  have hp := Finset.filter_card_add_filter_neg_card_eq_card
    (s := h.val.filter (fun e => w ∈ e.val)) (fun e => x ∈ e.val)
  have heq :
      ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => w ∈ e.val)).card +
      ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => w ∈ e.val)).card = d := by
    simpa only [Finset.filter_filter, and_comm, h.property w] using hp
  rw [link_split_degree] at heq
  omega

/-- Width one and equal link totals give a concrete one-step descent. -/
theorem descendingSwitch_of_width {n r d : ℕ}
    (h : State n r d) (x : Fin n) (target : Fin n → ℕ)
    (hx : target x = d)
    (hsum : ∑ w, linkDegree x w h = ∑ w, target w)
    (htarget : ∀ w, target w ≤ d)
    (haWidth : ∀ i j, i ≠ x → j ≠ x → target j ≤ target i + 1)
    (hbWidth : ∀ i j, i ≠ x → j ≠ x →
      (d - target i) ≤ (d - target j) + 1)
    (hp : 0 < linkExcess x target h) :
    ∃ a : AcceptedSwitch h,
      linkExcess x target a.destination + 1 = linkExcess x target h := by
  classical
  have hp' : 0 < ∑ w, (linkDegree x w h - target w) := hp
  obtain ⟨i, j, hi, hj, hij⟩ :=
    excess_deficit_vertices (linkDegree x · h) target hsum hp'
  have hxx : linkDegree x x h = d := by
    simpa [linkDegree] using h.property x
  have hxi : x ≠ i := by
    intro heq
    subst i
    omega
  have hxj : x ≠ j := by
    intro heq
    subst j
    omega
  have degree_le (w : Fin n) : linkDegree x w h ≤ d := by
    change (h.val.filter (fun e => x ∈ e.val ∧ w ∈ e.val)).card ≤ d
    calc
      _ ≤ (h.val.filter (fun e => w ∈ e.val)).card := by
        apply Finset.card_le_card
        intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
          (Finset.mem_filter.mp he).2.2⟩
      _ = d := h.property w
  have hci := degree_le i
  have hcj := degree_le j
  have hdir := residual_degree_directions hi hj (haWidth i j hxi.symm hxj.symm)
    (hbWidth i j hxi.symm hxj.symm) (Nat.add_sub_of_le (htarget i)).symm
    (Nat.add_sub_of_le (htarget j)).symm hci hcj
  have hlink : ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => j ∈ e.val)).card <
      ((h.val.filter (fun e => x ∈ e.val)).filter
        (fun e => i ∈ e.val)).card := by
    simpa only [link_split_degree] using hdir.1
  have havoid : ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => i ∈ e.val)).card <
      ((h.val.filter (fun e => x ∉ e.val)).filter
        (fun e => j ∈ e.val)).card := by
    simpa only [avoid_split_degree] using hdir.2
  exact descendingSwitch_of_split_degree_gt h x i j target hxi hxj hi hj hlink havoid

/-- The explicit width and total conditions discharge the old witness hypothesis. -/
theorem hasDescendingSwitch_of_width {n r d : ℕ}
    (x : Fin n) (target : Fin n → ℕ)
    (hx : target x = d)
    (hsum : ∀ h : State n r d,
      ∑ w, linkDegree x w h = ∑ w, target w)
    (htarget : ∀ w, target w ≤ d)
    (haWidth : ∀ i j, i ≠ x → j ≠ x → target j ≤ target i + 1)
    (hbWidth : ∀ i j, i ≠ x → j ≠ x →
      (d - target i) ≤ (d - target j) + 1) :
    HasDescendingSwitch (r := r) (d := d) x target := by
  intro h hp
  exact descendingSwitch_of_width h x target hx (hsum h) htarget
    haWidth hbWidth hp

/-- The total link degree is `r*d`, including the exceptional vertex. -/
theorem linkDegree_sum {n r d : ℕ} (h : State n r d) (x : Fin n) :
    (∑ w, linkDegree x w h) = r * d := by
  classical
  have hcard : (h.val.filter (fun e => x ∈ e.val)).card = d := h.property x
  calc
    (∑ w, linkDegree x w h) =
        ∑ w : Fin n, ∑ e ∈ h.val.filter (fun e => x ∈ e.val),
          if w ∈ e.val then 1 else 0 := by
            simp_rw [linkDegree, ← Finset.filter_filter, Finset.card_filter]
    _ = ∑ e ∈ h.val.filter (fun e => x ∈ e.val),
          ∑ w : Fin n, if w ∈ e.val then 1 else 0 := by rw [Finset.sum_comm]
    _ = r * d := by
      simp [Finset.sum_ite, show ∀ e : Edge n r, e.val.card = r from fun e => e.property,
        hcard, mul_comm]

/-- The 11-2 allocation, transported to the vertices other than `x`. -/
noncomputable def balancedTarget {n h : ℕ} (x : Fin n)
    (σ : Fin h ≃ {w : Fin n // w ≠ x}) (d q u : ℕ) (w : Fin n) : ℕ := by
  classical
  exact if hw : w = x then d else balancedAllocation q u (σ.symm ⟨w, hw⟩)

private theorem balancedAllocation_sum (h q u : ℕ) (hu : u ≤ h) :
    (∑ k : Fin h, balancedAllocation q u k) = h * q + u := by
  classical
  simp [balancedAllocation, Finset.sum_add_distrib, Finset.sum_ite]
  rw [← Fintype.card_subtype, Fintype.card_fin_lt_of_le hu]

private theorem balancedTarget_sum {n h : ℕ} (x : Fin n)
    (σ : Fin h ≃ {w : Fin n // w ≠ x}) (d q u : ℕ) :
    (∑ w, balancedTarget x σ d q u w) =
      d + ∑ k : Fin h, balancedAllocation q u k := by
  classical
  have hx : balancedTarget x σ d q u x = d := by simp [balancedTarget]
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (Finset.mem_univ x) (f := balancedTarget x σ d q u)
  rw [hx] at he
  have hs : (∑ w ∈ (Finset.univ : Finset (Fin n)).erase x,
      balancedTarget x σ d q u w) =
      ∑ k : Fin h, balancedAllocation q u k := by
    calc
      _ = ∑ w : {w : Fin n // w ≠ x}, balancedTarget x σ d q u w.val := by
        have hf : (Finset.univ : Finset (Fin n)).erase x =
            Finset.univ.filter (fun w => w ≠ x) := by ext w; simp
        rw [hf, ← Finset.sum_subtype_eq_sum_filter]
        simp
      _ = ∑ k : Fin h, balancedTarget x σ d q u (σ k).val := by
        exact (Fintype.sum_equiv σ
          (fun w : Fin h => balancedTarget x σ d q u (σ w).val)
          (fun w : {w : Fin n // w ≠ x} => balancedTarget x σ d q u w.val)
          (by intro w; simp)).symm
      _ = ∑ k : Fin h, balancedAllocation q u k := by
        apply Finset.sum_congr rfl
        intro k _
        simp [balancedTarget, (σ k).property]
  omega

/-- The 11-2 allocation supplies every hypothesis of the concrete descent theorem. -/
theorem hasDescendingSwitch_balanced {n h r d q u : ℕ}
    (x : Fin n) (σ : Fin h ≃ {w : Fin n // w ≠ x})
    (hd : BalancedData h d 0 q u)
    (hr : 0 < r) (htotal : h * q + u = (r - 1) * d) :
    HasDescendingSwitch (r := r) (d := d)
      x (balancedTarget x σ d q u) := by
  classical
  let target := balancedTarget x σ d q u
  have hx : target x = d := by simp [target, balancedTarget]
  have hsumTarget : (∑ w, target w) = r * d := by
    rw [balancedTarget_sum, balancedAllocation_sum h q u (Nat.le_of_lt hd.u_lt), htotal]
    have hre : (r - 1) + 1 = r := by omega
    calc
      d + (r - 1) * d = ((r - 1) + 1) * d := by ring
      _ = r * d := by rw [hre]
  have hsum (hstate : State n r d) :
      (∑ w, linkDegree x w hstate) = ∑ w, target w := by
    rw [linkDegree_sum, hsumTarget]
  have htarget (w : Fin n) : target w ≤ d := by
    by_cases hw : w = x
    · subst w; simp [hx]
    · have ha := balancedAllocation_le_sortedDegree hd (σ.symm ⟨w, hw⟩)
      simpa [target, balancedTarget, hw, sortedDegree] using ha
  have haWidth (i j : Fin n) (hi : i ≠ x) (hj : j ≠ x) :
      target j ≤ target i + 1 := by
    simp only [target, balancedTarget, dif_neg hi, dif_neg hj]
    unfold balancedAllocation
    split_ifs <;> omega
  have hbWidth (i j : Fin n) (hi : i ≠ x) (hj : j ≠ x) :
      d - target i ≤ d - target j + 1 := by
    have hw := balancedResidual_width hd (σ.symm ⟨i, hi⟩) (σ.symm ⟨j, hj⟩)
    simpa [target, balancedTarget, hi, hj, sortedDegree] using hw
  exact hasDescendingSwitch_of_width x target hx hsum htarget haWidth hbWidth

end RHM
