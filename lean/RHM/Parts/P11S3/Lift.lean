import RHM.Parts.P11S3

/-! Length-preserving lifts of switches in either child of a split.
Keep the deleted vertex as an unused label in both child families. -/
namespace RHM
open Finset
variable {n r d : ℕ}

abbrev EdgeFamily (n : ℕ) := Finset (Finset (Fin n))

/-- A simple switch, without any regularity restriction on the family. -/
def FamilyStep (F G : EdgeFamily n) : Prop :=
  ∃ e ∈ F, ∃ f ∈ F, ∃ i ∈ e, ∃ j ∈ f, i ∉ f ∧ j ∉ e ∧
    insert j (e.erase i) ∉ F ∧ insert i (f.erase j) ∉ F ∧
    G = insert (insert j (e.erase i)) (insert (insert i (f.erase j))
      ((F.erase e).erase f))

def rawEdges (h : State n r d) : EdgeFamily n := h.val.image Subtype.val

theorem realize_family_step (h : State n r d) {G : EdgeFamily n}
    (p : FamilyStep (rawEdges h) G) :
    ∃ k, LegalStep h k ∧ rawEdges k = G := by
  obtain ⟨E, hE, F, hF, i, hi, j, hj, hif, hje, ha, hb, rfl⟩ := p
  obtain ⟨e, he, rfl⟩ := mem_image.mp hE
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hF
  have ef : e ≠ f := by rintro rfl; exact hif hi
  let t : OrientedSwitch n r d h := ⟨e, f, he, hf, ef, i, j, hi, hj, hif, hje⟩
  have na : t.newFirst ∉ h.val := fun m => ha (mem_image.mpr ⟨_, m, rfl⟩)
  have nb : t.newSecond ∉ h.val := fun m => hb (mem_image.mpr ⟨_, m, rfl⟩)
  let a : AcceptedSwitch h := ⟨t, na, nb⟩
  refine ⟨a.destination, ⟨a, rfl⟩, ?_⟩
  change t.updated.image Subtype.val = _
  rw [OrientedSwitch.updated, image_insert, image_insert,
    image_erase Subtype.val_injective, image_erase Subtype.val_injective]
  rfl

def Avoids (x : Fin n) (F : EdgeFamily n) := ∀ e ∈ F, x ∉ e

def restore (x : Fin n) (L : EdgeFamily n) : EdgeFamily n :=
  L.image (insert x)

theorem restore_mem {x : Fin n} {L : EdgeFamily n} {e : Finset (Fin n)}
    (hl : Avoids x L) (he : x ∉ e) :
    insert x e ∈ restore x L ↔ e ∈ L := by
  refine ⟨fun m => ?_, fun m => mem_image.mpr ⟨_, m, rfl⟩⟩
  obtain ⟨f, hf, eq⟩ := mem_image.mp m
  have := congrArg (fun s : Finset (Fin n) => s.erase x) eq
  simp [hl f hf, he] at this
  exact this ▸ hf

theorem restore_erase {x : Fin n} {L : EdgeFamily n} {e : Finset (Fin n)}
    (hl : Avoids x L) (he : x ∉ e) :
    restore x (L.erase e) = (restore x L).erase (insert x e) := by
  ext z
  simp only [restore, mem_image, mem_erase]
  constructor
  · rintro ⟨f, ⟨ne, hf⟩, rfl⟩
    refine ⟨fun eq => ne ?_, f, hf, rfl⟩
    simpa [hl f hf, he] using congrArg (fun s : Finset (Fin n) => s.erase x) eq
  · rintro ⟨ne, f, hf, rfl⟩
    exact ⟨f, ⟨fun eq => ne (eq ▸ rfl), hf⟩, rfl⟩

theorem lift_link_step {x : Fin n} {L M B : EdgeFamily n}
    (hl : Avoids x L) (hb : Avoids x B) (p : FamilyStep L M) :
    FamilyStep (restore x L ∪ B) (restore x M ∪ B) := by
  obtain ⟨e, he, f, hf, i, hi, j, hj, hif, hje, ha, hn, rfl⟩ := p
  have xe := hl e he
  have xf := hl f hf
  have ix : i ≠ x := by rintro rfl; exact xe hi
  have jx : j ≠ x := by rintro rfl; exact xf hj
  have out (z : Finset (Fin n)) : insert x z ∉ B :=
    fun m => hb _ m (mem_insert_self _ _)
  refine ⟨insert x e, mem_union_left _ ((restore_mem hl xe).mpr he),
    insert x f, mem_union_left _ ((restore_mem hl xf).mpr hf),
    i, mem_insert_of_mem hi, j, mem_insert_of_mem hj,
    by simp [ix, hif], by simp [jx, hje], ?_⟩
  have eq1 : insert j ((insert x e).erase i) = insert x (insert j (e.erase i)) := by
    rw [erase_insert_of_ne ix.symm, insert_comm]
  have eq2 : insert i ((insert x f).erase j) = insert x (insert i (f.erase j)) := by
    rw [erase_insert_of_ne jx.symm, insert_comm]
  rw [eq1, eq2]
  have xa : x ∉ insert j (e.erase i) := by simp [jx.symm, xe]
  have xb : x ∉ insert i (f.erase j) := by simp [ix.symm, xf]
  refine ⟨by simp [out, restore_mem hl xa, ha], by simp [out, restore_mem hl xb, hn], ?_⟩
  have hl' : Avoids x (L.erase e) := fun z hz => hl z (mem_erase.mp hz).2
  simp only [restore, image_insert, insert_union, erase_union_distrib, erase_eq_of_not_mem (out _)]
  have eq := restore_erase hl' xf
  rw [restore_erase hl xe] at eq
  unfold restore at eq
  rw [eq]

theorem lift_avoid_step {x : Fin n} {L B C : EdgeFamily n}
    (hb : Avoids x B) (p : FamilyStep B C) :
    FamilyStep (restore x L ∪ B) (restore x L ∪ C) := by
  obtain ⟨e, he, f, hf, i, hi, j, hj, hif, hje, ha, hn, rfl⟩ := p
  have xe := hb e he
  have xf := hb f hf
  have xi : x ≠ i := by rintro rfl; exact xe hi
  have xj : x ≠ j := by rintro rfl; exact xf hj
  have out (z : Finset (Fin n)) (hz : x ∉ z) : z ∉ restore x L := by
    intro m
    obtain ⟨w, _, rfl⟩ := mem_image.mp m
    exact hz (mem_insert_self _ _)
  refine ⟨e, mem_union_right _ he, f, mem_union_right _ hf, i, hi, j, hj, hif, hje,
    fun m => (mem_union.mp m).elim (out _ (by simp [xj, xe])) ha,
    fun m => (mem_union.mp m).elim (out _ (by simp [xi, xf])) hn, ?_⟩
  simp only [union_insert, erase_union_distrib, erase_eq_of_not_mem (out e xe),
    erase_eq_of_not_mem (out f xf)]

theorem FamilyStep.avoids {x : Fin n} {F G : EdgeFamily n}
    (p : FamilyStep F G) (h : Avoids x F) : Avoids x G := by
  obtain ⟨e, he, f, hf, i, hi, j, hj, _, _, _, _, rfl⟩ := p
  have xe := h e he
  have xf := h f hf
  have xi : x ≠ i := by rintro rfl; exact xe hi
  have xj : x ≠ j := by rintro rfl; exact xf hj
  intro z hz
  simp only [mem_insert, mem_erase] at hz
  rcases hz with rfl | rfl | ⟨_, _, m⟩
  · simp [xj, xe]
  · simp [xi, xf]
  · exact h z m

/-- A path counted in single switches. -/
inductive SwitchPath {α : Type*} (R : α → α → Prop) (a : α) : ℕ → α → Prop
  | nil : SwitchPath R a 0 a
  | snoc {m b c} : SwitchPath R a m b → R b c → SwitchPath R a (m+1) c

namespace SwitchPath
variable {α : Type*} {R : α → α → Prop} {a b c : α} {s t : ℕ}

theorem append (p : SwitchPath R a s b) (q : SwitchPath R b t c) :
    SwitchPath R a (s+t) c := by
  induction q with
  | nil => exact p
  | snoc _ step ih => exact ih.snoc step

theorem reach (p : SwitchPath R a s b) : Relation.ReflTransGen R a b := by
  induction p with
  | nil => exact .refl
  | snoc _ step ih => exact ih.tail step

theorem liftFamily {x : Fin n} {F G : EdgeFamily n}
    (p : SwitchPath FamilyStep F s G) (h : Avoids x F)
    (embed : EdgeFamily n → EdgeFamily n)
    (step : ∀ {U V}, Avoids x U → FamilyStep U V → FamilyStep (embed U) (embed V)) :
    SwitchPath FamilyStep (embed F) s (embed G) ∧ Avoids x G := by
  induction p with
  | nil => exact ⟨.nil, h⟩
  | snoc _ move ih => exact ⟨ih.1.snoc (step ih.2 move), move.avoids ih.2⟩

theorem realize {G : EdgeFamily n} (h : State n r d)
    (p : SwitchPath FamilyStep (rawEdges h) s G) :
    ∃ k, SwitchPath LegalStep h s k ∧ rawEdges k = G := by
  induction p with
  | nil => exact ⟨h, .nil, rfl⟩
  | snoc _ move ih =>
    obtain ⟨k, path, rfl⟩ := ih
    obtain ⟨l, step, eq⟩ := realize_family_step k move
    exact ⟨l, path.snoc step, eq⟩
end SwitchPath

theorem lift_both_children {x : Fin n} {L M B C : EdgeFamily n} {s t : ℕ}
    {h k : State n r d} (hh : rawEdges h = restore x L ∪ B)
    (hk : rawEdges k = restore x M ∪ C) (hl : Avoids x L) (hb : Avoids x B)
    (p : SwitchPath FamilyStep L s M) (q : SwitchPath FamilyStep B t C) :
    SwitchPath LegalStep h (s+t) k := by
  have left := (p.liftFamily hl (fun U => restore x U ∪ B)
    (fun hu step => lift_link_step hu hb step)).1
  have right := (q.liftFamily hb (fun V => restore x M ∪ V)
    (fun hv step => lift_avoid_step hv step)).1
  have path := left.append right
  rw [← hh, ← hk] at path
  obtain ⟨l, walk, eq⟩ := path.realize h
  have lk : l = k := by
    apply Subtype.ext
    ext e
    have he := Finset.ext_iff.mp eq e.val
    simpa [rawEdges, Subtype.val_injective.eq_iff] using he
  exact lk ▸ walk

def linkChild (x : Fin n) (F : EdgeFamily n) : EdgeFamily n :=
  (F.filter (fun e => x ∈ e)).image (fun e => e.erase x)

def avoidChild (x : Fin n) (F : EdgeFamily n) : EdgeFamily n :=
  F.filter (fun e => x ∉ e)

theorem split_raw (x : Fin n) (F : EdgeFamily n) :
    F = restore x (linkChild x F) ∪ avoidChild x F := by
  ext e
  simp only [restore, linkChild, avoidChild, mem_union, mem_image, mem_filter]
  constructor
  · intro he
    by_cases hx : x ∈ e
    · exact Or.inl ⟨_, ⟨e, ⟨he, hx⟩, rfl⟩, insert_erase hx⟩
    · exact Or.inr ⟨he, hx⟩
  · rintro (⟨_, ⟨f, ⟨hf, hx⟩, rfl⟩, rfl⟩ | ⟨he, _⟩)
    · rwa [insert_erase hx]
    · exact he

theorem lift_child_switch_paths (x : Fin n) {h k : State n r d} {s t : ℕ}
    (p : SwitchPath FamilyStep (linkChild x (rawEdges h)) s (linkChild x (rawEdges k)))
    (q : SwitchPath FamilyStep (avoidChild x (rawEdges h)) t (avoidChild x (rawEdges k))) :
    SwitchPath LegalStep h (s+t) k := by
  refine lift_both_children (split_raw x _) (split_raw x _) ?_ ?_ p q
  · intro e he
    obtain ⟨f, _, rfl⟩ := mem_image.mp he
    simp
  · exact fun _ he => (mem_filter.mp he).2

end RHM
