import RHM.Seats.Recovery
import RHM.Parts.P12S2

namespace RHM.Seats
open P12S1 P12S2 Finset Classical
variable {n q k r : ℕ} (x : SimpleArr n q k r) (a b : Seat k r)

abbrev edgeAt (i : Fin k) := blockEdge x.val x.property i
abbrev label := vertexAt x.val a.1 a.2
abbrev moved := swapArr s(a,b) x.val

theorem moved_vertex (c : Seat k r) :
    vertexAt (moved x a b) c.1 c.2 = label x (Equiv.swap a b c) := by
  simp [vertexAt, moved, swapArr, seatSwap_mk, label]

theorem moved_other (i : Fin k) (ha : i ≠ a.1) (hb : i ≠ b.1) :
    blockVerts (moved x a b) i = (edgeAt x i).val := by
  change univ.image _ = univ.image (vertexAt x.val i)
  apply image_congr
  intro j _
  exact (moved_vertex x a b (i,j)).trans (by
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (congrArg Prod.fst h))
      (fun h => hb (congrArg Prod.fst h))])

theorem moved_first (h : a.1 ≠ b.1) :
    blockVerts (moved x a b) a.1 = replaceVertex (edgeAt x a.1) (label x a) (label x b) := by
  have ha : vertexAt (moved x a b) a.1 a.2 = label x b := by
    simpa using moved_vertex x a b a
  have ho (i : Fin r) (hi : i ≠ a.2) :
      vertexAt (moved x a b) a.1 i = vertexAt x.val a.1 i := by
    exact (moved_vertex x a b (a.1,i)).trans (by
      rw [Equiv.swap_apply_of_ne_of_ne (fun (e : (a.1,i) = a) => hi (congrArg Prod.snd e))
        (fun (e : (a.1,i) = b) => h (by simpa using congrArg Prod.fst e))])
  ext v
  simp only [replaceVertex, mem_insert, mem_erase, edgeAt, blockEdge, mem_blockVerts_iff]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i = a.2
    · exact Or.inl (hi ▸ ha)
    rw [ho i hi]
    exact Or.inr ⟨(x.property.1 _).ne hi, i,rfl⟩
  · rintro (rfl | ⟨hne,i,rfl⟩)
    · exact ⟨_,ha⟩
    exact ⟨i,ho i (fun e => hne (congrArg (vertexAt x.val a.1) e))⟩

theorem moved_comm : moved x a b = moved x b a := by
  unfold moved
  rw [Sym2.eq_swap]

theorem family_perm {y : Arr n q k r} (hy : IsSimple y) (p : Equiv.Perm (Fin k))
    (he : ∀ i, blockVerts y i = (edgeAt x (p i)).val) :
    family y hy = family x.val x.property := by
  apply Subtype.ext
  ext e
  rw [mem_family_iff, mem_family_iff]
  have hh (i) : blockEdge y hy i = edgeAt x (p i) := Subtype.ext (he i)
  simp_rw [hh]
  exact (p.surjective.exists (p := fun i => edgeAt x i = e)).symm

theorem active_blocks (ht : Active s(a,b) x) : a.1 ≠ b.1 := by
  obtain ⟨hy,hn⟩ := ht
  intro h
  apply hn
  apply family_perm x hy (Equiv.refl _)
  intro i
  ext v
  change v ∈ blockVerts (moved x a b) i ↔ v ∈ blockVerts x.val i
  rw [mem_blockVerts_iff, mem_blockVerts_iff]
  have hf (c : Seat k r) : (Equiv.swap a b c).1 = c.1 := by
    simp only [Equiv.swap_apply_def]
    split_ifs with e f
    · rw [e,h]
    · rw [f,h]
    · rfl
  constructor
  · rintro ⟨j,rfl⟩
    rw [moved_vertex x a b (i,j)]
    exact ⟨_,by unfold label; rw [hf]⟩
  · rintro ⟨j,rfl⟩
    have he := moved_vertex x a b (Equiv.swap a b (i,j))
    rw [hf, Equiv.swap_apply_self] at he
    exact ⟨_,he⟩


theorem active_out (ht : Active s(a,b) x) : label x b ∉ (edgeAt x a.1).val := by
  have hd := active_blocks x a b ht
  obtain ⟨hy,hn⟩ := ht
  intro hv
  by_cases he : label x a = label x b
  · apply hn
    apply family_perm x hy (Equiv.refl _)
    intro i
    change blockVerts (moved x a b) i = (edgeAt x i).val
    by_cases hi : i = a.1
    · rw [hi, moved_first x a b hd, replaceVertex, he, insert_erase hv]
    by_cases hj : i = b.1
    · rw [hj, moved_comm, moved_first x b a hd.symm, replaceVertex, he, insert_erase]
      exact mem_blockVerts_iff.mpr ⟨_,rfl⟩
    exact moved_other x a b i hi hj
  have hc : (blockVerts (moved x a b) a.1).card = r := card_blockVerts hy _
  rw [moved_first x a b hd, replaceVertex, insert_eq_of_mem (mem_erase.mpr ⟨Ne.symm he,hv⟩)] at hc
  exact (card_erase_lt_of_mem (show label x a ∈ (edgeAt x a.1).val from
    mem_blockVerts_iff.mpr ⟨_,rfl⟩)).ne (hc.trans (edgeAt x a.1).property.symm)

def oriented (ht : Active s(a,b) x) : OrientedSwitch n r q (family x.val x.property) :=
  ⟨edgeAt x a.1, edgeAt x b.1, mem_family_iff.mpr ⟨_,rfl⟩, mem_family_iff.mpr ⟨_,rfl⟩,
    (blockEdge_injective x.property).ne (active_blocks x a b ht), label x a, label x b,
    mem_blockVerts_iff.mpr ⟨_,rfl⟩, mem_blockVerts_iff.mpr ⟨_,rfl⟩,
    active_out x b a (by rw [Sym2.eq_swap]; exact ht), active_out x a b ht⟩

theorem active_absent (ht : Active s(a,b) x) :
    (oriented x a b ht).newFirst ∉ (family x.val x.property).val := by
  have hd := active_blocks x a b ht
  have hy : IsSimple (moved x a b) := ht.choose
  rintro hm
  obtain ⟨i,hi⟩ := mem_family_iff.mp hm
  have hf : blockVerts (moved x a b) a.1 = (edgeAt x i).val :=
    (moved_first x a b hd).trans (congrArg Subtype.val hi.symm)
  by_cases ha : i = a.1
  · subst i
    exact (oriented x a b ht).newFirst_ne_first hi.symm
  by_cases hb : i = b.1
  · subst i
    apply ht.choose_spec
    apply family_perm x hy (Equiv.swap a.1 b.1)
    intro j
    by_cases hj : j = a.1
    · rw [hj, Equiv.swap_apply_left]; exact hf
    by_cases he : j = b.1
    · rw [he, Equiv.swap_apply_right, moved_comm, moved_first x b a hd.symm]
      have eq : edgeAt x b.1 = (oriented x a b ht).newFirst := hi
      rw [eq]
      exact replaceVertex_reverse _ _ _ (oriented x a b ht).u_mem (oriented x a b ht).v_out
    rw [Equiv.swap_apply_of_ne_of_ne hj he]
    exact moved_other x a b j hj he
  exact ha (hy.2 ((moved_other x a b i ha hb).trans hf.symm))


def accepted (ht : Active s(a,b) x) : AcceptedSwitch (family x.val x.property) :=
  ⟨oriented x a b ht, active_absent x a b ht,
    active_absent x b a (by rw [Sym2.eq_swap]; exact ht)⟩

theorem recovered (ht : Active s(a,b) x) :
    selectedSeats x (accepted x a b ht) = (a,b) := by
  have aux (c d : Seat k r) (he : edgeAt x c.1 = edgeAt x d.1)
      (hv : label x c = label x d) : c = d := by
    obtain ⟨i,j⟩ := c
    obtain ⟨l,m⟩ := d
    have h : i = l := blockEdge_injective x.property he
    subst l
    exact Prod.ext rfl (x.property.1 i hv)
  exact Prod.ext (aux _ _ (selectedSeats_first_edge x _) (selectedSeats_first_vertex x _))
    (aux _ _ (selectedSeats_second_edge x _) (selectedSeats_second_vertex x _))

noncomputable abbrev dest (t : Sym2 (Seat k r)) := family (act t x).val (act t x).property

theorem realizes (p : AcceptedSwitch (family x.val x.property))
    (hp : selectedSeats x p = (a,b)) :
    Active s(a,b) x ∧ dest x s(a,b) = p.destination := by
  have hd := selectedSeats_blocks_ne x p
  have e := selectedSeats_first_edge x p
  have g := selectedSeats_second_edge x p
  have u := selectedSeats_first_vertex x p
  have v := selectedSeats_second_vertex x p
  rw [hp] at hd e g u v
  change a.1 ≠ b.1 at hd
  change edgeAt x a.1 = _ at e
  change edgeAt x b.1 = _ at g
  change label x a = _ at u
  change label x b = _ at v
  let y := moved x a b
  have f1 : blockVerts y a.1 = p.proposal.newFirst.val := by
    rw [moved_first x a b hd,e,u,v]; rfl
  have f2 : blockVerts y b.1 = p.proposal.newSecond.val := by
    unfold y
    rw [moved_comm,moved_first x b a hd.symm,g,v,u]; rfl
  have cover : ∀ z ∈ p.destination.val, ∃ i, blockVerts y i = z.val := by
    intro z hz
    change z ∈ p.proposal.updated at hz
    simp only [OrientedSwitch.updated, mem_insert, mem_erase] at hz
    rcases hz with rfl | rfl | ⟨hg,he,hm⟩
    · exact ⟨_,f1⟩
    · exact ⟨_,f2⟩
    obtain ⟨i,rfl⟩ := mem_family_iff.mp hm
    exact ⟨i,moved_other x a b i (fun h => he (h ▸ e)) (fun h => hg (h ▸ g))⟩
  have hc : p.destination.val.card = k := by
    rw [state_edge_count_eq _ (family x.val x.property) (Nat.zero_lt_of_lt a.2.isLt)]
    simp [family,card_image_of_injective _ (blockEdge_injective x.property)]
  let D := p.destination.val.image Subtype.val
  have dc : D.card = k := by
    rw [show D = _ from rfl,card_image_of_injective _ Subtype.val_injective,hc]
  have eq : D = univ.image (blockVerts y) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi⟩ := cover w hw
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    rw [dc]
    exact card_image_le.trans (by simp)
  have inj {m : ℕ} {α : Type} [DecidableEq α] (f : Fin m → α)
      (h : (univ.image f).card = (univ : Finset (Fin m)).card) : Function.Injective f :=
    fun i j hij => (card_image_iff.mp h) (mem_univ i) (mem_univ j) hij
  have hy : IsSimple y := by
    constructor
    · intro i
      have hm : blockVerts y i ∈ D := eq.symm ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨w,_,hw⟩ := mem_image.mp hm
      apply inj
      change (blockVerts y i).card = _
      rw [← hw,w.property,card_univ,Fintype.card_fin]
    apply inj
    rw [← eq,dc,card_univ,Fintype.card_fin]
  have heq : family y hy = p.destination := by
    apply Subtype.ext
    ext z
    rw [mem_family_iff]
    constructor
    · rintro ⟨i,rfl⟩
      have hm : blockVerts y i ∈ D := by rw [eq]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨w,hw,he⟩ := mem_image.mp hm
      exact (show w = blockEdge y hy i from Subtype.ext he) ▸ hw
    intro hz
    obtain ⟨i,hi⟩ := cover z hz
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨⟨hy,?_⟩,?_⟩
  · intro h
    apply p.first_absent
    have hm : p.proposal.newFirst ∈ p.destination.val := p.proposal.newFirst_mem_updated
    rwa [heq.symm.trans h] at hm
  exact (congrArg (fun z : SimpleArr n q k r => family z.val z.property)
    (act_of_simple (x := x) (t := s(a,b)) hy)).trans heq


abbrev ToSeat (y : State n r q) :=
  {t : Sym2 (Seat k r) // Active t x ∧ dest x t = y}

theorem hasProposal (y : State n r q) (t : ToSeat x y) :
    ∃ p : AcceptedSwitch (family x.val x.property), p.destination = y ∧
      s((selectedSeats x p).1,(selectedSeats x p).2) = t.val := by
  obtain ⟨t,ht,hd⟩ := t
  induction t using Sym2.inductionOn with
  | _ c d =>
    let p := accepted x c d ht
    have hp : selectedSeats x p = (c,d) := recovered x c d ht
    exact ⟨p,(realizes x c d p hp).2.symm.trans hd,by rw [hp]⟩

noncomputable def orientedFiberEquiv (y : State n r q) :
    Bool × ToSeat x y ≃ AcceptedSwitch.Fiber (family x.val x.property) y := by
  let P := AcceptedSwitch (family x.val x.property)
  let pair (p : P) := s((selectedSeats x p).1,(selectedSeats x p).2)
  let pick (t : ToSeat x y) := (hasProposal x y t).choose
  let chooseP (z : Bool × ToSeat x y) := if z.1 then (pick z.2).flip else pick z.2
  have spec (z : Bool × ToSeat x y) :
      (chooseP z).destination = y ∧ pair (chooseP z) = z.2.val := by
    obtain ⟨i,t⟩ := z
    have ht := (hasProposal x y t).choose_spec
    cases i
    · exact ht
    change (pick t).flip.destination = y ∧ pair (pick t).flip = t.val
    rw [AcceptedSwitch.flip_destination]
    refine ⟨ht.1,?_⟩
    unfold pair
    rw [selectedSeats_flip,Sym2.eq_swap]
    exact ht.2
  refine (Equiv.ofBijective (fun z => (⟨chooseP z,(spec z).1⟩ :
    {p : AcceptedSwitch (family x.val x.property) // p.destination = y})) ?_).trans
      (AcceptedSwitch.fiberAsSubtype _ _).symm
  constructor
  · rintro ⟨i,t⟩ ⟨j,u⟩ h
    have e : chooseP (i,t) = chooseP (j,u) := congrArg Subtype.val h
    have et : t = u := Subtype.ext (((spec (i,t)).2.symm.trans
      (congrArg pair e)).trans (spec (j,u)).2)
    subst u
    cases i <;> cases j
    · rfl
    · exact False.elim ((pick t).flip_ne e.symm)
    · exact False.elim ((pick t).flip_ne e)
    · rfl
  · rintro ⟨p,hp⟩
    have hr := realizes x _ _ p (show selectedSeats x p =
      ((selectedSeats x p).1,(selectedSeats x p).2) from rfl)
    let t : ToSeat x y := ⟨pair p,hr.1,hr.2.trans hp⟩
    have h : pair (pick t) = pair p := (hasProposal x y t).choose_spec.2
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨(false,t),Subtype.ext (selectedSeats_injective x (Prod.ext h1 h2))⟩
    refine ⟨(true,t),Subtype.ext (selectedSeats_injective x ?_)⟩
    change selectedSeats x (pick t).flip = selectedSeats x p
    rw [selectedSeats_flip]
    exact Prod.ext h2 h1

theorem proposalCount_eq_twice (y : State n r q) :
    proposalCount acceptedMove (family x.val x.property) y =
      2 * Fintype.card (ToSeat x y) := by
  rw [acceptedProposalCount_eq_fiber_card, ← Fintype.card_congr (orientedFiberEquiv x y),
    Fintype.card_prod,Fintype.card_bool]

end RHM.Seats
