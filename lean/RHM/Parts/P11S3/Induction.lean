import RHM.Parts.P11S3.Balance

namespace RHM.Family
open Finset
variable {n r : ℕ} {S : Finset (Fin n)} {F G : EdgeFamily n} {x : Fin n}

def remaining (F : EdgeFamily n) (x w : Fin n) := if w = x then 0 else deg F w

theorem On.split (h : On S r F) (x : Fin n) :
    Split (S.erase x) r (deg F x) (F.card - deg F x) (remaining F x)
      (linkChild x F) (avoidChild x F) := by
  have inj : Set.InjOn (fun e : Finset (Fin n) => e.erase x)
      ↑(F.filter (fun e => x ∈ e)) := by
    intro e he f hf eq
    simpa only [insert_erase (mem_filter.mp he).2, insert_erase (mem_filter.mp hf).2]
      using congrArg (insert x) eq
  constructor
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨m, hx⟩ := mem_filter.mp hz
    refine ⟨fun w hw => mem_erase.mpr ⟨(mem_erase.mp hw).1,
      (h z m).1 (mem_erase.mp hw).2⟩, ?_⟩
    rw [card_erase_of_mem hx, (h z m).2]
  · intro e he
    obtain ⟨m, hx⟩ := mem_filter.mp he
    refine ⟨fun w hw => mem_erase.mpr ⟨?_, (h e m).1 hw⟩, (h e m).2⟩
    rintro rfl
    contradiction
  · exact card_image_iff.mpr inj
  · have eq := filter_card_add_filter_neg_card_eq_card (s := F) (fun e => x ∈ e)
    unfold avoidChild deg
    omega
  · intro w
    unfold remaining deg linkChild avoidChild
    rw [filter_image, card_image_iff.mpr (inj.mono (filter_subset _ _))]
    by_cases hw : w = x
    · subst w
      simp [filter_filter]
    · simpa only [filter_filter, mem_erase, hw, ne_eq, not_false_eq_true, true_and,
        if_false, and_comm] using
        filter_card_add_filter_neg_card_eq_card (s := F.filter (fun e => w ∈ e))
          (fun e => x ∈ e)

def ConnectedOn (S : Finset (Fin n)) : Prop :=
  ∀ {r : ℕ} {F G : EdgeFamily n}, On S r F → On S r G → F.card = G.card →
    deg F = deg G → Width S F →
    ∃ m, SwitchPath FamilyStep F m G ∧ m ≤ r*(r-1)*F.card

theorem connect_split (h : On S r F) (k : On S r G) (card : F.card = G.card)
    (degrees : deg F = deg G) (width : Width (S.erase x) F)
    (ih : ConnectedOn (S.erase x)) :
    ∃ m, SwitchPath FamilyStep F m G ∧ m ≤ r*(r-1)*F.card := by
  have a := h.split x
  have b := k.split x
  have rem : remaining F x = remaining G x := by unfold remaining; rw [degrees]
  rw [← card, ← rem, ← degrees] at b
  have hx : x ∉ S.erase x := by simp
  obtain ⟨M,C,t,wm,wc⟩ := a.balanced hx (by
    intro i hi j hj
    simpa [remaining, (mem_erase.mp hi).1, (mem_erase.mp hj).1] using width i hi j hj)
  obtain ⟨U,V,u,du,dv,p,_⟩ := Split.normalize hx t wm wc a
  obtain ⟨W,Z,w,dw,dz,_,q⟩ := Split.normalize hx t wm wc b
  obtain ⟨s,ps,bs⟩ := ih u.left w.left (u.cl.trans w.cl.symm) (du.trans dw.symm)
    (by unfold Width; rw [du]; exact wm)
  obtain ⟨z,pz,bz⟩ := ih u.right w.right (u.cb.trans w.cb.symm) (dv.trans dz.symm)
    (by unfold Width; rw [dv]; exact wc)
  have left := (ps.liftFamily (u.left.avoids hx) (fun A => join x A V)
    (fun hu step => lift_link_step hu (u.right.avoids hx) step)).1
  have right := (pz.liftFamily (u.right.avoids hx) (fun A => join x W A)
    (fun hv step => lift_avoid_step hv step)).1
  have walk := ((p.append left).append right).append q
  unfold join at walk
  rw [← split_raw x F, ← split_raw x G] at walk
  refine ⟨_,walk,?_⟩
  rw [u.cl, Nat.sub_sub] at bs
  rw [u.cb] at bz
  have c := diameter_cost_le (r := r) (m := F.card) (x := deg F x)
    (a := excess (linkChild x F) M + excess (linkChild x G) M)
    (card_filter_le _ _) (by
      rw [mul_assoc, two_mul]
      exact Nat.add_le_add (a.bound M) (b.bound M)) bs bz
  omega

theorem connected (S : Finset (Fin n)) : ConnectedOn S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r F G h k card degrees width
    rcases S.eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · subst S
      have sub : F ⊆ G := by
        intro e he
        have pos : 0 < G.card := card ▸ card_pos.mpr ⟨e,he⟩
        obtain ⟨f,hf⟩ := card_pos.mp pos
        have eq : e = f := Subset.antisymm ((h e he).1.trans (empty_subset _))
          ((k f hf).1.trans (empty_subset _))
        exact eq.symm ▸ hf
      have eq := eq_of_subset_of_card_le sub card.symm.le
      subst G
      exact ⟨0,.nil,Nat.zero_le _⟩
    · exact connect_split (x := x) h k card degrees
        (fun i hi j hj => width i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
        (ih _ (erase_ssubset hx))

/-- At most one exceptional degree, on an arbitrary active set. -/
theorem exceptional_bound (h : On S r F) (k : On S r G) (card : F.card = G.card)
    (degrees : deg F = deg G) (width : Width (S.erase x) F) :
    ∃ m, SwitchPath FamilyStep F m G ∧ m ≤ r*(r-1)*F.card :=
  connect_split h k card degrees width (connected _)

end RHM.Family
