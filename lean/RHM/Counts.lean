import RHM.Seats

/-! Local counting tools for RHM-13. All moves in `Seats` are unordered seat pairs;
the corresponding accepted proposals in `Seats.Recovery` are ordered. -/
namespace RHM.Counts

open Finset RHM.P12S1

variable {n q k r : ℕ}

/-- With a fixed old edge, the new edge determines both exchanged vertices. -/
theorem replaceVertex_pair_injective (B : RHM.Edge n r)
    {u v u' v' : Fin n} (hu : u ∈ B.val) (hu' : u' ∈ B.val)
    (hv : v ∉ B.val) (hv' : v' ∉ B.val)
    (he : RHM.replaceVertex B u v = RHM.replaceVertex B u' v') :
    u = u' ∧ v = v' := by
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  have hne' : u' ≠ v' := fun h => hv' (h ▸ hu')
  have hu_abs : u ∉ RHM.replaceVertex B u v := by
    simp [RHM.replaceVertex, hne]
  have hu_eq : u = u' := by
    by_contra h
    have hm : u ∈ RHM.replaceVertex B u' v' := by
      simp [RHM.replaceVertex, h, hu]
    exact hu_abs (he ▸ hm)
  subst u'
  have hv_mem : v ∈ RHM.replaceVertex B u v := by
    simp [RHM.replaceVertex]
  have hv_eq : v = v' := by
    by_contra h
    have hm : v ∉ RHM.replaceVertex B u v' := by
      simp [RHM.replaceVertex, h, hv]
    exact hm (he ▸ hv_mem)
  exact ⟨rfl, hv_eq⟩

/-- A prescribed nonempty vertex set occurs in at most `q` input blocks. -/
theorem blocks_containing_subset_le (x : SimpleArr n q k r)
    (A : Finset (Fin n)) (v : Fin n) (hv : v ∈ A) :
    (univ.filter (fun b : Fin k => A ⊆ blockVerts x.1 b)).card ≤ q := by
  calc
    (univ.filter (fun b : Fin k => A ⊆ blockVerts x.1 b)).card ≤
        (univ.filter (fun b : Fin k => v ∈ blockVerts x.1 b)).card := by
          apply card_le_card
          intro b hb
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2 hv⟩
    _ = q := card_blocks_containing x.2 v

/-- The same bound when the prescribed set is only known to be nonempty. -/
theorem blocks_containing_nonempty_le (x : SimpleArr n q k r)
    (A : Finset (Fin n)) (hA : A.Nonempty) :
    (univ.filter (fun b : Fin k => A ⊆ blockVerts x.1 b)).card ≤ q := by
  obtain ⟨v, hv⟩ := hA
  exact blocks_containing_subset_le x A v hv

/-- Distinct `r`-edges share at most `r-1` vertices. -/
theorem card_inter_distinct_edges_le (B e : RHM.Edge n r) (h : B ≠ e) :
    (B.val ∩ e.val).card ≤ r - 1 := by
  have hneq : B.val ∩ e.val ≠ B.val := by
    intro heq
    have hs : B.val ⊆ e.val := by
      intro v hv
      exact mem_inter.mp (heq.symm ▸ hv) |>.2
    apply h
    apply Subtype.ext
    exact eq_of_subset_of_card_le hs (by rw [B.property, e.property])
  have hlt : (B.val ∩ e.val).card < B.val.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hneq⟩)
  rw [B.property] at hlt
  omega

/-- The parameter space for creating `e` in the partner block has size at most `(r-1)q`. -/
theorem partner_parameters_card_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (hr : 2 ≤ r) (hBe : B ≠ e) :
    Fintype.card (Σ u : {v : Fin n // v ∈ B.val ∩ e.val},
      {b : Fin k // e.val.erase u.1 ⊆ blockVerts x.1 b}) ≤ (r - 1) * q := by
  classical
  have hnonempty (u : {v : Fin n // v ∈ B.val ∩ e.val}) :
      (e.val.erase u.1).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_inter.mp u.2).2, e.property]
    omega
  calc
    Fintype.card (Σ u : {v : Fin n // v ∈ B.val ∩ e.val},
      {b : Fin k // e.val.erase u.1 ⊆ blockVerts x.1 b}) =
        ∑ u : {v : Fin n // v ∈ B.val ∩ e.val},
          Fintype.card {b : Fin k // e.val.erase u.1 ⊆ blockVerts x.1 b} :=
            Fintype.card_sigma
    _ ≤ ∑ _u : {v : Fin n // v ∈ B.val ∩ e.val}, q := by
          apply sum_le_sum
          intro u _
          simpa [Fintype.card_subtype] using
            blocks_containing_nonempty_le x (e.val.erase u.1) (hnonempty u)
    _ = (B.val ∩ e.val).card * q := by simp [Fintype.card_subtype]
    _ ≤ (r - 1) * q := Nat.mul_le_mul_right q (card_inter_distinct_edges_le B e hBe)

/-- Accepted *ordered* proposals whose first old edge and first new edge are fixed.
The second input edge has at most `q` possible blocks. -/
theorem ordered_first_output_count_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) :
    Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧ a.proposal.newFirst = e} ≤ q := by
  classical
  let T := {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧ a.proposal.newFirst = e}
  by_cases hT : Nonempty T
  · let a₀ : T := Classical.choice hT
    let v := a₀.1.proposal.v
    have pair (a b : T) : a.1.proposal.u = b.1.proposal.u ∧
        a.1.proposal.v = b.1.proposal.v := by
      have he : RHM.replaceVertex B a.1.proposal.u a.1.proposal.v =
          RHM.replaceVertex B b.1.proposal.u b.1.proposal.v := by
        have h := congrArg Subtype.val (a.2.2.trans b.2.2.symm)
        change RHM.replaceVertex a.1.proposal.first a.1.proposal.u a.1.proposal.v =
          RHM.replaceVertex b.1.proposal.first b.1.proposal.u b.1.proposal.v at h
        rwa [a.2.1, b.2.1] at h
      exact replaceVertex_pair_injective B
        (by simpa [a.2.1] using a.1.proposal.u_mem)
        (by simpa [b.2.1] using b.1.proposal.u_mem)
        (by simpa [a.2.1] using a.1.proposal.v_out)
        (by simpa [b.2.1] using b.1.proposal.v_out) he
    have hv (a : T) : a.1.proposal.v = v := (pair a a₀).2
    let target := {b : Fin k // v ∈ blockVerts x.1 b}
    let map (a : T) : target := ⟨RHM.Seats.blockOfEdge x
      ⟨a.1.proposal.second, a.1.proposal.second_mem⟩, by
        change v ∈ (blockEdge x.1 x.2 (RHM.Seats.blockOfEdge x
          ⟨a.1.proposal.second, a.1.proposal.second_mem⟩)).val
        rw [RHM.Seats.blockOfEdge_spec]
        exact (hv a).symm ▸ a.1.proposal.v_mem⟩
    have hinj : Function.Injective map := by
      intro a b hab
      apply Subtype.ext
      apply RHM.AcceptedSwitch.key_injective
      simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
      have hsecond : a.1.proposal.second = b.1.proposal.second := by
        calc
          a.1.proposal.second = blockEdge x.1 x.2
              (RHM.Seats.blockOfEdge x ⟨a.1.proposal.second, a.1.proposal.second_mem⟩) :=
                by simpa using (RHM.Seats.blockOfEdge_spec x
                  ⟨a.1.proposal.second, a.1.proposal.second_mem⟩).symm
          _ = blockEdge x.1 x.2
              (RHM.Seats.blockOfEdge x ⟨b.1.proposal.second, b.1.proposal.second_mem⟩) := by
                exact congrArg (blockEdge x.1 x.2) (congrArg Subtype.val hab)
          _ = b.1.proposal.second := by
                simpa using RHM.Seats.blockOfEdge_spec x
                  ⟨b.1.proposal.second, b.1.proposal.second_mem⟩
      exact ⟨a.2.1.trans b.2.1.symm, hsecond, (pair a b).1, (pair a b).2⟩
    change Fintype.card T ≤ q
    calc
      Fintype.card T ≤ Fintype.card target := Fintype.card_le_of_injective map hinj
      _ = q := by
        simpa [target, Fintype.card_subtype] using card_blocks_containing x.2 v
  · have : IsEmpty T := not_nonempty_iff.mp hT
    change Fintype.card T ≤ q
    simp

/-- If the fixed input is the first edge and the specified output is the second,
the proposal is encoded by the sent vertex and the second input block. -/
theorem ordered_partner_output_count_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (hr : 2 ≤ r) (hBe : B ≠ e) :
    Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧ a.proposal.newSecond = e} ≤ (r - 1) * q := by
  classical
  let T := {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧ a.proposal.newSecond = e}
  let Target := Σ u : {v : Fin n // v ∈ B.val ∩ e.val},
      {b : Fin k // e.val.erase u.1 ⊆ blockVerts x.1 b}
  have hu_e (a : T) : a.1.proposal.u ∈ e.val := by
    have he := congrArg Subtype.val a.2.2
    change RHM.replaceVertex a.1.proposal.second a.1.proposal.v
      a.1.proposal.u = e.val at he
    rw [← he]
    simp [RHM.replaceVertex]
  have hsubset (a : T) : e.val.erase a.1.proposal.u ⊆
      a.1.proposal.second.val := by
    intro w hw
    have he := congrArg Subtype.val a.2.2
    change RHM.replaceVertex a.1.proposal.second a.1.proposal.v
      a.1.proposal.u = e.val at he
    have hm : w ∈ RHM.replaceVertex a.1.proposal.second a.1.proposal.v
        a.1.proposal.u := by rw [he]; exact (mem_erase.mp hw).2
    rcases (by simpa only [RHM.replaceVertex, mem_insert, mem_erase] using hm :
      w = a.1.proposal.u ∨
        (w ≠ a.1.proposal.v ∧ w ∈ a.1.proposal.second.val)) with h | h
    · exact False.elim ((mem_erase.mp hw).1 h)
    · exact h.2
  let encode (a : T) : Target :=
    ⟨⟨a.1.proposal.u, mem_inter.mpr
      ⟨by simpa [a.2.1] using a.1.proposal.u_mem, hu_e a⟩⟩,
      ⟨RHM.Seats.blockOfEdge x
        ⟨a.1.proposal.second, a.1.proposal.second_mem⟩, by
          change e.val.erase a.1.proposal.u ⊆
            (blockEdge x.1 x.2 (RHM.Seats.blockOfEdge x
              ⟨a.1.proposal.second, a.1.proposal.second_mem⟩)).val
          rw [RHM.Seats.blockOfEdge_spec]
          exact hsubset a⟩⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    have hu : a.1.proposal.u = b.1.proposal.u :=
      congrArg (fun z : Target => z.1.1) hab
    have hb : RHM.Seats.blockOfEdge x
        ⟨a.1.proposal.second, a.1.proposal.second_mem⟩ =
        RHM.Seats.blockOfEdge x
        ⟨b.1.proposal.second, b.1.proposal.second_mem⟩ := by
      exact congrArg (fun z : Target => z.2.1) hab
    have hs : a.1.proposal.second = b.1.proposal.second := by
      calc
        a.1.proposal.second = blockEdge x.1 x.2
            (RHM.Seats.blockOfEdge x
              ⟨a.1.proposal.second, a.1.proposal.second_mem⟩) := by
                simpa using (RHM.Seats.blockOfEdge_spec x
                  ⟨a.1.proposal.second, a.1.proposal.second_mem⟩).symm
        _ = blockEdge x.1 x.2
            (RHM.Seats.blockOfEdge x
              ⟨b.1.proposal.second, b.1.proposal.second_mem⟩) := congrArg _ hb
        _ = b.1.proposal.second := by
              simpa using RHM.Seats.blockOfEdge_spec x
                ⟨b.1.proposal.second, b.1.proposal.second_mem⟩
    have hv : a.1.proposal.v = b.1.proposal.v := by
      have he : RHM.replaceVertex a.1.proposal.second a.1.proposal.v
          a.1.proposal.u = RHM.replaceVertex b.1.proposal.second
          b.1.proposal.v b.1.proposal.u := by
        exact congrArg Subtype.val (a.2.2.trans b.2.2.symm)
      rw [hs, hu] at he
      exact (replaceVertex_pair_injective b.1.proposal.second
        (by simpa [hs] using a.1.proposal.v_mem) b.1.proposal.v_mem
        (by simpa [hs, hu] using a.1.proposal.u_out)
        b.1.proposal.u_out he).1
    apply Subtype.ext
    apply RHM.AcceptedSwitch.key_injective
    simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
    exact ⟨a.2.1.trans b.2.1.symm, hs, hu, hv⟩
  change Fintype.card T ≤ (r - 1) * q
  exact (Fintype.card_le_of_injective encode hinj).trans
    (partner_parameters_card_le x B e hr hBe)

/-- Fixed first input and either specified output: at most `r q` ordered proposals.
The first input edge is fixed, so each unordered seat move has one orientation here. -/
theorem ordered_fixed_input_output_count_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (hr : 2 ≤ r) (hBe : B ≠ e) :
    Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧
        (a.proposal.newFirst = e ∨ a.proposal.newSecond = e)} ≤ r * q := by
  classical
  let U := (Finset.univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.first = B ∧ a.proposal.newFirst = e)
  let V := (Finset.univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.first = B ∧ a.proposal.newSecond = e)
  have hcard : Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧
        (a.proposal.newFirst = e ∨ a.proposal.newSecond = e)} = (U ∪ V).card := by
    simp only [Fintype.card_subtype]
    rw [← filter_or]
    congr 1
    ext a
    simp [U, V, and_or_left]
  calc
    _ = (U ∪ V).card := hcard
    _ ≤ U.card + V.card := card_union_le U V
    _ ≤ q + (r - 1) * q := by
          apply Nat.add_le_add
          · simpa [U, Fintype.card_subtype] using ordered_first_output_count_le x B e
          · simpa [V, Fintype.card_subtype] using
              ordered_partner_output_count_le x B e hr hBe
    _ = r * q := by
          have h : 1 + (r - 1) = r := by omega
          calc
            q + (r - 1) * q = (1 + (r - 1)) * q := by ring
            _ = r * q := by rw [h]

/-- Unordered seat moves represented by an accepted proposal with first input `B`
and one output `e`. The existential forgets the ordering of the two seats. -/
noncomputable def fixedInputOutputMoves (x : SimpleArr n q k r) (B e : RHM.Edge n r) :
    Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun t => ∃ a : RHM.AcceptedSwitch (family x.1 x.2),
    a.proposal.first = B ∧
    (a.proposal.newFirst = e ∨ a.proposal.newSecond = e) ∧
    s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2) = t)

/-- The fixed-input/fixed-output `rq` bound for unordered seat pairs. -/
theorem fixedInputOutputMoves_card_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (hr : 2 ≤ r) (hBe : B ≠ e) :
    (fixedInputOutputMoves x B e).card ≤ r * q := by
  classical
  let T := {t : RHM.Seats.SeatPair (k := k) (r := r) //
    t ∈ fixedInputOutputMoves x B e}
  have witnesses (t : T) : ∃ a : RHM.AcceptedSwitch (family x.1 x.2),
      a.proposal.first = B ∧
      (a.proposal.newFirst = e ∨ a.proposal.newSecond = e) ∧
      s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2) = t.1 := by
    simpa only [fixedInputOutputMoves, mem_filter, mem_univ, true_and] using t.2
  let chooseP (t : T) : RHM.AcceptedSwitch (family x.1 x.2) :=
    Classical.choose (witnesses t)
  have spec (t : T) :
      (chooseP t).proposal.first = B ∧
      ((chooseP t).proposal.newFirst = e ∨ (chooseP t).proposal.newSecond = e) ∧
      s((RHM.Seats.selectedSeats x (chooseP t)).1,
        (RHM.Seats.selectedSeats x (chooseP t)).2) = t.1 :=
    Classical.choose_spec (witnesses t)
  let encode (t : T) : {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B ∧
        (a.proposal.newFirst = e ∨ a.proposal.newSecond = e)} :=
    ⟨chooseP t, (spec t).1, (spec t).2.1⟩
  have hinj : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    have hp : chooseP t = chooseP u := congrArg Subtype.val h
    calc
      t.1 = s((RHM.Seats.selectedSeats x (chooseP t)).1,
          (RHM.Seats.selectedSeats x (chooseP t)).2) := (spec t).2.2.symm
      _ = s((RHM.Seats.selectedSeats x (chooseP u)).1,
          (RHM.Seats.selectedSeats x (chooseP u)).2) := by rw [hp]
      _ = u.1 := (spec u).2.2
  calc
    (fixedInputOutputMoves x B e).card = Fintype.card T := by
      simp [T, Fintype.card_subtype]
    _ ≤ _ := (Fintype.card_le_of_injective encode hinj).trans
      (ordered_fixed_input_output_count_le x B e hr hBe)

/-- Every counted unordered seat pair is an active move. -/
theorem fixedInputOutputMoves_active (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : t ∈ fixedInputOutputMoves x B e) : RHM.P12S2.Active t x := by
  classical
  obtain ⟨a, _, _, heq⟩ : ∃ a : RHM.AcceptedSwitch (family x.1 x.2),
      a.proposal.first = B ∧
      (a.proposal.newFirst = e ∨ a.proposal.newSecond = e) ∧
      s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2) = t := by
    simpa only [fixedInputOutputMoves, mem_filter, mem_univ, true_and] using ht
  rw [← heq]
  exact (RHM.Seats.realizes x _ _ a rfl).1

/-- Direct seat formulation of the fixed input/output condition. -/
noncomputable def directFixedInputOutputMoves (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun t => ∃ a b : RHM.P12S1.Seat k r,
    ∃ ht : RHM.P12S2.Active s(a,b) x,
      t = s(a,b) ∧ RHM.Seats.edgeAt x a.1 = B ∧
      ((RHM.Seats.oriented x a b ht).newFirst = e ∨
        (RHM.Seats.oriented x a b ht).newSecond = e))

theorem directFixedInputOutputMoves_eq (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) :
    directFixedInputOutputMoves x B e = fixedInputOutputMoves x B e := by
  classical
  ext t
  simp only [directFixedInputOutputMoves, fixedInputOutputMoves,
    mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a,b,ht,rfl,hB,he⟩
    let p := RHM.Seats.accepted x a b ht
    refine ⟨p, ?_, ?_, ?_⟩
    · exact hB
    · exact he
    · rw [RHM.Seats.recovered]
  · rintro ⟨p,hB,he,hpair⟩
    let a := (RHM.Seats.selectedSeats x p).1
    let b := (RHM.Seats.selectedSeats x p).2
    have ht : RHM.P12S2.Active s(a,b) x :=
      (RHM.Seats.realizes x a b p rfl).1
    have hacc : RHM.Seats.accepted x a b ht = p := by
      apply RHM.Seats.selectedSeats_injective x
      rw [RHM.Seats.recovered]
    refine ⟨a,b,ht,hpair.symm,?_,?_⟩
    · exact (RHM.Seats.selectedSeats_first_edge x p).trans hB
    · have hp := congrArg RHM.AcceptedSwitch.proposal hacc
      change RHM.Seats.oriented x a b ht = p.proposal at hp
      rw [hp]
      exact he

theorem directFixedInputOutputMoves_card_le (x : SimpleArr n q k r)
    (B e : RHM.Edge n r) (hr : 2 ≤ r) (hBe : B ≠ e) :
    (directFixedInputOutputMoves x B e).card ≤ r * q := by
  rw [directFixedInputOutputMoves_eq]
  exact fixedInputOutputMoves_card_le x B e hr hBe

/-- With both ordered input edges fixed, there are at most `r²` proposals. -/
theorem ordered_two_inputs_count_le (F : RHM.State n r q)
    (B C : RHM.Edge n r) :
    Fintype.card {a : RHM.AcceptedSwitch F //
      a.proposal.first = B ∧ a.proposal.second = C} ≤ r * r := by
  classical
  let T := {a : RHM.AcceptedSwitch F //
    a.proposal.first = B ∧ a.proposal.second = C}
  let encode (a : T) : B.val × C.val :=
    (⟨a.1.proposal.u, by simpa [a.2.1] using a.1.proposal.u_mem⟩,
     ⟨a.1.proposal.v, by simpa [a.2.2] using a.1.proposal.v_mem⟩)
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply RHM.AcceptedSwitch.key_injective
    simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
    exact ⟨a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm,
      congrArg (fun z : B.val × C.val => z.1.1) hab,
      congrArg (fun z : B.val × C.val => z.2.1) hab⟩
  change Fintype.card T ≤ r * r
  calc
    Fintype.card T ≤ Fintype.card (B.val × C.val) :=
      Fintype.card_le_of_injective encode hinj
    _ = r * r := by simp [B.property, C.property]

/-- With both ordered output edges fixed, reverse replacement gives `r²` choices. -/
theorem ordered_two_outputs_count_le (F : RHM.State n r q)
    (e h : RHM.Edge n r) :
    Fintype.card {a : RHM.AcceptedSwitch F //
      a.proposal.newFirst = e ∧ a.proposal.newSecond = h} ≤ r * r := by
  classical
  let T := {a : RHM.AcceptedSwitch F //
    a.proposal.newFirst = e ∧ a.proposal.newSecond = h}
  let encode (a : T) : e.val × h.val :=
    (⟨a.1.proposal.v, by
      have hm : a.1.proposal.v ∈ a.1.proposal.newFirst.val := by
        simp [RHM.OrientedSwitch.newFirst, RHM.replaceVertex]
      simpa [a.2.1] using hm⟩,
     ⟨a.1.proposal.u, by
      have hm : a.1.proposal.u ∈ a.1.proposal.newSecond.val := by
        simp [RHM.OrientedSwitch.newSecond, RHM.replaceVertex]
      simpa [a.2.2] using hm⟩)
  have hinj : Function.Injective encode := by
    intro a b hab
    have hv : a.1.proposal.v = b.1.proposal.v :=
      congrArg (fun z : e.val × h.val => z.1.1) hab
    have hu : a.1.proposal.u = b.1.proposal.u :=
      congrArg (fun z : e.val × h.val => z.2.1) hab
    have hf : a.1.proposal.first = b.1.proposal.first := by
      apply Subtype.ext
      calc
        a.1.proposal.first.val = RHM.replaceVertex e a.1.proposal.v
            a.1.proposal.u := by
              simpa [a.2.1] using (RHM.OrientedSwitch.newFirst_reverse a.1.proposal).symm
        _ = RHM.replaceVertex e b.1.proposal.v b.1.proposal.u := by rw [hv, hu]
        _ = b.1.proposal.first.val := by
              simpa [b.2.1] using RHM.OrientedSwitch.newFirst_reverse b.1.proposal
    have hs : a.1.proposal.second = b.1.proposal.second := by
      apply Subtype.ext
      calc
        a.1.proposal.second.val = RHM.replaceVertex h a.1.proposal.u
            a.1.proposal.v := by
              simpa [a.2.2] using (RHM.OrientedSwitch.newSecond_reverse a.1.proposal).symm
        _ = RHM.replaceVertex h b.1.proposal.u b.1.proposal.v := by rw [hu, hv]
        _ = b.1.proposal.second.val := by
              simpa [b.2.2] using RHM.OrientedSwitch.newSecond_reverse b.1.proposal
    apply Subtype.ext
    apply RHM.AcceptedSwitch.key_injective
    simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
    exact ⟨hf, hs, hu, hv⟩
  change Fintype.card T ≤ r * r
  calc
    Fintype.card T ≤ Fintype.card (e.val × h.val) :=
      Fintype.card_le_of_injective encode hinj
    _ = r * r := by simp [e.property, h.property]

/-- Unordered moves with two prescribed ordered old edges. -/
noncomputable def twoInputMoves (x : SimpleArr n q k r)
    (B C : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.first = B ∧ a.proposal.second = C)).image
    (fun a => s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2))

theorem twoInputMoves_card_le (x : SimpleArr n q k r) (B C : RHM.Edge n r) :
    (twoInputMoves x B C).card ≤ r * r := by
  classical
  calc
    (twoInputMoves x B C).card ≤
        ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
          (fun a => a.proposal.first = B ∧ a.proposal.second = C)).card := by
            unfold twoInputMoves
            exact card_image_le
    _ ≤ r * r := by
          simpa [Fintype.card_subtype] using
            ordered_two_inputs_count_le (family x.1 x.2) B C

/-- Unordered moves with two prescribed ordered new edges. -/
noncomputable def twoOutputMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.newFirst = e ∧ a.proposal.newSecond = h)).image
    (fun a => s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2))

theorem twoOutputMoves_card_le (x : SimpleArr n q k r) (e h : RHM.Edge n r) :
    (twoOutputMoves x e h).card ≤ r * r := by
  classical
  calc
    (twoOutputMoves x e h).card ≤
        ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
          (fun a => a.proposal.newFirst = e ∧ a.proposal.newSecond = h)).card := by
            unfold twoOutputMoves
            exact card_image_le
    _ ≤ r * r := by
          simpa [Fintype.card_subtype] using
            ordered_two_outputs_count_le (family x.1 x.2) e h

/-- A present edge changes precisely when it is one of the two old edges. -/
theorem accepted_removes_iff {F : RHM.State n r q} (a : RHM.AcceptedSwitch F)
    (e : RHM.Edge n r) (he : e ∈ F.val) :
    e ∉ a.destination.val ↔ e = a.proposal.first ∨ e = a.proposal.second := by
  have hn₁ : e ≠ a.proposal.newFirst := by
    intro h; exact a.first_absent (h ▸ he)
  have hn₂ : e ≠ a.proposal.newSecond := by
    intro h; exact a.second_absent (h ▸ he)
  change e ∉ a.proposal.updated ↔ _
  simp only [RHM.OrientedSwitch.updated, mem_insert, mem_erase, hn₁, hn₂,
    false_or, not_and, not_not]
  tauto

/-- An absent edge changes precisely when it is one of the two new edges. -/
theorem accepted_creates_iff {F : RHM.State n r q} (a : RHM.AcceptedSwitch F)
    (e : RHM.Edge n r) (he : e ∉ F.val) :
    e ∈ a.destination.val ↔ e = a.proposal.newFirst ∨ e = a.proposal.newSecond := by
  change e ∈ a.proposal.updated ↔ _
  simp [RHM.OrientedSwitch.updated, he]

/-- A proposal remains accepted after another proposal when their old edges
and new edges do not interfere. This is the state-level core of the `L_t`
restriction argument. -/
def transportAccepted {F : RHM.State n r q}
    (p s : RHM.AcceptedSwitch F)
    (h₁₁ : p.proposal.first ≠ s.proposal.first)
    (h₁₂ : p.proposal.first ≠ s.proposal.second)
    (h₂₁ : p.proposal.second ≠ s.proposal.first)
    (h₂₂ : p.proposal.second ≠ s.proposal.second)
    (h₃₁ : p.proposal.newFirst ≠ s.proposal.newFirst)
    (h₃₂ : p.proposal.newFirst ≠ s.proposal.newSecond)
    (h₄₁ : p.proposal.newSecond ≠ s.proposal.newFirst)
    (h₄₂ : p.proposal.newSecond ≠ s.proposal.newSecond) :
    RHM.AcceptedSwitch s.destination := by
  have hm₁ : p.proposal.first ∈ s.destination.val := by
    change p.proposal.first ∈ s.proposal.updated
    simp [RHM.OrientedSwitch.updated, p.proposal.first_mem, h₁₁, h₁₂]
  have hm₂ : p.proposal.second ∈ s.destination.val := by
    change p.proposal.second ∈ s.proposal.updated
    simp [RHM.OrientedSwitch.updated, p.proposal.second_mem, h₂₁, h₂₂]
  have ha : p.proposal.newFirst ∉ s.destination.val := by
    change p.proposal.newFirst ∉ s.proposal.updated
    simp [RHM.OrientedSwitch.updated, p.first_absent, h₃₁, h₃₂]
  have hb : p.proposal.newSecond ∉ s.destination.val := by
    change p.proposal.newSecond ∉ s.proposal.updated
    simp [RHM.OrientedSwitch.updated, p.second_absent, h₄₁, h₄₂]
  exact ⟨⟨p.proposal.first, p.proposal.second, hm₁, hm₂, p.proposal.distinct,
    p.proposal.u, p.proposal.v, p.proposal.u_mem, p.proposal.v_mem,
    p.proposal.u_out, p.proposal.v_out⟩, ha, hb⟩

/-- Recover an accepted proposal's seats from its old edges and selected
vertices, the converse direction to `selectedSeats_first/second_*`. -/
theorem selectedSeats_eq_of_data (x : SimpleArr n q k r)
    (p : RHM.AcceptedSwitch (family x.1 x.2))
    (a b : RHM.P12S1.Seat k r)
    (h₁ : RHM.Seats.edgeAt x a.1 = p.proposal.first)
    (h₂ : RHM.Seats.edgeAt x b.1 = p.proposal.second)
    (h₃ : RHM.Seats.label x a = p.proposal.u)
    (h₄ : RHM.Seats.label x b = p.proposal.v) :
    RHM.Seats.selectedSeats x p = (a,b) := by
  have firstBlock : (RHM.Seats.selectedSeats x p).1.1 = a.1 := by
    apply blockEdge_injective x.2
    exact (RHM.Seats.selectedSeats_first_edge x p).trans h₁.symm
  have secondBlock : (RHM.Seats.selectedSeats x p).2.1 = b.1 := by
    apply blockEdge_injective x.2
    exact (RHM.Seats.selectedSeats_second_edge x p).trans h₂.symm
  have firstSeat : (RHM.Seats.selectedSeats x p).1.2 = a.2 := by
    apply x.2.1 a.1
    have h := RHM.Seats.selectedSeats_first_vertex x p
    rw [firstBlock] at h
    exact h.trans h₃.symm
  have secondSeat : (RHM.Seats.selectedSeats x p).2.2 = b.2 := by
    apply x.2.1 b.1
    have h := RHM.Seats.selectedSeats_second_vertex x p
    rw [secondBlock] at h
    exact h.trans h₄.symm
  exact Prod.ext (Prod.ext firstBlock firstSeat) (Prod.ext secondBlock secondSeat)

private theorem castAccepted_key {F G : RHM.State n r q} (h : F = G)
    (p : RHM.AcceptedSwitch F) :
    RHM.AcceptedSwitch.key (h ▸ p) = RHM.AcceptedSwitch.key p := by
  cases h
  rfl

/-- A seat swap leaves every other numbered block unchanged. -/
theorem edgeAt_after_other_swap (x : SimpleArr n q k r)
    (a b : RHM.P12S1.Seat k r) (hs : RHM.P12S2.Active s(a,b) x)
    (c : Fin k) (hca : c ≠ a.1) (hcb : c ≠ b.1) :
    RHM.Seats.edgeAt (RHM.P12S2.act s(a,b) x) c = RHM.Seats.edgeAt x c := by
  apply Subtype.ext
  change blockVerts (RHM.P12S2.act s(a,b) x).1 c = blockVerts x.1 c
  rw [RHM.P12S2.act_of_simple hs.1]
  exact RHM.Seats.moved_other x a b c hca hcb

theorem label_after_other_swap (x : SimpleArr n q k r)
    (a b : RHM.P12S1.Seat k r) (hs : RHM.P12S2.Active s(a,b) x)
    (c : RHM.P12S1.Seat k r) (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1) :
    RHM.Seats.label (RHM.P12S2.act s(a,b) x) c = RHM.Seats.label x c := by
  change vertexAt (RHM.P12S2.act s(a,b) x).1 c.1 c.2 = vertexAt x.1 c.1 c.2
  rw [RHM.P12S2.act_of_simple hs.1]
  exact (RHM.Seats.moved_vertex x a b c).trans (by
    rw [Equiv.swap_apply_of_ne_of_ne
      (fun h => hca (congrArg Prod.fst h))
      (fun h => hcb (congrArg Prod.fst h))])

theorem blocks_disjoint_of_four_ne (a b c d : RHM.P12S1.Seat k r)
    (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1)
    (hda : d.1 ≠ a.1) (hdb : d.1 ≠ b.1) :
    Disjoint (RHM.Seats.blocks s(c,d)) (RHM.Seats.blocks s(a,b)) := by
  simp [RHM.Seats.blocks, RHM.Seats.endpoints, Finset.disjoint_left,
    hca, hcb, hda, hdb]

/-- A disjoint swap preserves activity of `t` if it creates neither output
edge of `t`. The hypotheses are expressed using the two accepted proposals. -/
theorem active_after_other_swap (x : SimpleArr n q k r)
    (a b c d : RHM.P12S1.Seat k r)
    (hs : RHM.P12S2.Active s(a,b) x)
    (ht : RHM.P12S2.Active s(c,d) x)
    (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1)
    (hda : d.1 ≠ a.1) (hdb : d.1 ≠ b.1)
    (h₃₁ : (RHM.Seats.accepted x c d ht).proposal.newFirst ≠
      (RHM.Seats.accepted x a b hs).proposal.newFirst)
    (h₃₂ : (RHM.Seats.accepted x c d ht).proposal.newFirst ≠
      (RHM.Seats.accepted x a b hs).proposal.newSecond)
    (h₄₁ : (RHM.Seats.accepted x c d ht).proposal.newSecond ≠
      (RHM.Seats.accepted x a b hs).proposal.newFirst)
    (h₄₂ : (RHM.Seats.accepted x c d ht).proposal.newSecond ≠
      (RHM.Seats.accepted x a b hs).proposal.newSecond) :
    RHM.P12S2.Active s(c,d) (RHM.P12S2.act s(a,b) x) := by
  let p := RHM.Seats.accepted x c d ht
  let s₀ := RHM.Seats.accepted x a b hs
  have hinputs₁₁ : p.proposal.first ≠ s₀.proposal.first :=
    (blockEdge_injective x.2).ne hca
  have hinputs₁₂ : p.proposal.first ≠ s₀.proposal.second :=
    (blockEdge_injective x.2).ne hcb
  have hinputs₂₁ : p.proposal.second ≠ s₀.proposal.first :=
    (blockEdge_injective x.2).ne hda
  have hinputs₂₂ : p.proposal.second ≠ s₀.proposal.second :=
    (blockEdge_injective x.2).ne hdb
  let p' := transportAccepted p s₀ hinputs₁₁ hinputs₁₂ hinputs₂₁ hinputs₂₂
    h₃₁ h₃₂ h₄₁ h₄₂
  have hdest : RHM.Seats.dest x s(a,b) = s₀.destination :=
    (RHM.Seats.realizes x a b s₀ (RHM.Seats.recovered x a b hs)).2
  let xs := RHM.P12S2.act s(a,b) x
  have hfamily : family xs.1 xs.2 = s₀.destination := hdest
  let p'' : RHM.AcceptedSwitch (family xs.1 xs.2) := hfamily.symm ▸ p'
  have hkey : RHM.AcceptedSwitch.key p'' = RHM.AcceptedSwitch.key p' :=
    castAccepted_key hfamily.symm p'
  have hfirst : p''.proposal.first = RHM.Seats.edgeAt x c.1 := by
    exact congrArg (fun z => z.1) hkey
  have hsecond : p''.proposal.second = RHM.Seats.edgeAt x d.1 := by
    exact congrArg (fun z => z.2.1) hkey
  have hu : p''.proposal.u = RHM.Seats.label x c := by
    exact congrArg (fun z => z.2.2.1) hkey
  have hv : p''.proposal.v = RHM.Seats.label x d := by
    exact congrArg (fun z => z.2.2.2) hkey
  have hp : RHM.Seats.selectedSeats xs p'' = (c,d) := by
    apply selectedSeats_eq_of_data xs p'' c d
    · exact (edgeAt_after_other_swap x a b hs c.1 hca hcb).trans hfirst.symm
    · exact (edgeAt_after_other_swap x a b hs d.1 hda hdb).trans hsecond.symm
    · exact (label_after_other_swap x a b hs c hca hcb).trans hu.symm
    · exact (label_after_other_swap x a b hs d hda hdb).trans hv.symm
  exact (RHM.Seats.realizes xs c d p'' hp).1

/-- The unordered seat pair associated with an accepted ordered proposal. -/
noncomputable def seatPairOf (x : SimpleArr n q k r)
    (a : RHM.AcceptedSwitch (family x.1 x.2)) :
    RHM.Seats.SeatPair (k := k) (r := r) :=
  s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2)

theorem seatPairOf_flip (x : SimpleArr n q k r)
    (a : RHM.AcceptedSwitch (family x.1 x.2)) :
    seatPairOf x a.flip = seatPairOf x a := by
  simp only [seatPairOf, RHM.Seats.selectedSeats_flip]
  exact Sym2.eq_swap

/-- At a fixed arrangement, the two orientations are the only accepted
proposals representing a given unordered seat move. -/
theorem accepted_eq_or_flip_of_seatPair_eq (x : SimpleArr n q k r)
    (p q₀ : RHM.AcceptedSwitch (family x.1 x.2))
    (h : seatPairOf x p = seatPairOf x q₀) : p = q₀ ∨ p = q₀.flip := by
  have hpair := (Sym2.mk_eq_mk_iff.mp h)
  rcases hpair with heq | heq
  · exact Or.inl (RHM.Seats.selectedSeats_injective x heq)
  · apply Or.inr
    apply RHM.Seats.selectedSeats_injective x
    rw [RHM.Seats.selectedSeats_flip]
    exact heq

/-- Choose one of the two oriented accepted proposals representing an active
unordered seat move. Counts below do not depend on this choice. -/
noncomputable def proposalFor (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) : RHM.AcceptedSwitch (family x.1 x.2) :=
  (RHM.Seats.hasProposal x (RHM.Seats.dest x t) ⟨t,ht,rfl⟩).choose

theorem proposalFor_seatPair (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) : seatPairOf x (proposalFor x t ht) = t :=
  (RHM.Seats.hasProposal x (RHM.Seats.dest x t) ⟨t,ht,rfl⟩).choose_spec.2

def oldEdges {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    Finset (RHM.Edge n r) := {p.proposal.first, p.proposal.second}

def newEdges {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    Finset (RHM.Edge n r) := {p.proposal.newFirst, p.proposal.newSecond}

theorem oldEdges_flip {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    oldEdges p.flip = oldEdges p := by
  change {p.proposal.second, p.proposal.first} =
    {p.proposal.first, p.proposal.second}
  exact Finset.pair_comm _ _

theorem newEdges_flip {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    newEdges p.flip = newEdges p := by
  change {p.proposal.newSecond, p.proposal.newFirst} =
    {p.proposal.newFirst, p.proposal.newSecond}
  exact Finset.pair_comm _ _

theorem oldEdges_card {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    (oldEdges p).card = 2 := by
  simp [oldEdges, p.proposal.distinct]

theorem newEdges_card {F : RHM.State n r q} (p : RHM.AcceptedSwitch F) :
    (newEdges p).card = 2 := by
  simp [newEdges, p.proposal.newEdges_ne]

/-- Old and new edge sets of an active seat move, empty for an inactive move. -/
noncomputable def inputEdges (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r)) : Finset (RHM.Edge n r) :=
  by
    classical
    exact if ht : RHM.P12S2.Active t x then oldEdges (proposalFor x t ht) else ∅

noncomputable def outputEdges (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r)) : Finset (RHM.Edge n r) :=
  by
    classical
    exact if ht : RHM.P12S2.Active t x then newEdges (proposalFor x t ht) else ∅

theorem inputEdges_of_active (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) :
    inputEdges x t = oldEdges (proposalFor x t ht) := by
  classical
  simp [inputEdges, ht]

theorem outputEdges_of_active (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) :
    outputEdges x t = newEdges (proposalFor x t ht) := by
  classical
  simp [outputEdges, ht]

theorem inputEdges_eq_oldEdges (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x)
    (p : RHM.AcceptedSwitch (family x.1 x.2))
    (hp : seatPairOf x p = t) : inputEdges x t = oldEdges p := by
  rw [inputEdges_of_active x t ht]
  rcases accepted_eq_or_flip_of_seatPair_eq x (proposalFor x t ht) p
    ((proposalFor_seatPair x t ht).trans hp.symm) with he | he
  · rw [he]
  · rw [he, oldEdges_flip]

theorem outputEdges_eq_newEdges (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x)
    (p : RHM.AcceptedSwitch (family x.1 x.2))
    (hp : seatPairOf x p = t) : outputEdges x t = newEdges p := by
  rw [outputEdges_of_active x t ht]
  rcases accepted_eq_or_flip_of_seatPair_eq x (proposalFor x t ht) p
    ((proposalFor_seatPair x t ht).trans hp.symm) with he | he
  · rw [he]
  · rw [he, newEdges_flip]

theorem inputEdges_card_of_active (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) : (inputEdges x t).card = 2 := by
  rw [inputEdges_of_active x t ht]
  exact oldEdges_card _

theorem inputEdges_eq_blocks_image (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) :
    inputEdges x t = (RHM.Seats.blocks t).image (blockEdge x.1 x.2) := by
  induction t using Sym2.inductionOn with
  | _ a b =>
    let p := RHM.Seats.accepted x a b ht
    have hp : seatPairOf x p = s(a,b) := by
      simp [seatPairOf, p, RHM.Seats.recovered]
    rw [inputEdges_eq_oldEdges x s(a,b) ht p hp]
    simp [oldEdges, RHM.Seats.blocks, RHM.Seats.endpoints, p, RHM.Seats.accepted,
      RHM.Seats.oriented, RHM.Seats.edgeAt]

theorem inputEdges_disjoint_iff_blocks (x : SimpleArr n q k r)
    (t s : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) (hs : RHM.P12S2.Active s x) :
    Disjoint (inputEdges x t) (inputEdges x s) ↔
      Disjoint (RHM.Seats.blocks t) (RHM.Seats.blocks s) := by
  rw [inputEdges_eq_blocks_image x t ht, inputEdges_eq_blocks_image x s hs]
  exact Finset.disjoint_image (blockEdge_injective x.2)

theorem outputEdges_card_of_active (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) : (outputEdges x t).card = 2 := by
  rw [outputEdges_of_active x t ht]
  exact newEdges_card _


/-- Two distinct old edges determine the orientation of their unordered move. -/
theorem orient_two_old (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h)
    (a : RHM.AcceptedSwitch (family x.1 x.2))
    (he : e = a.proposal.first ∨ e = a.proposal.second)
    (hh : h = a.proposal.first ∨ h = a.proposal.second) :
    ∃ b : RHM.AcceptedSwitch (family x.1 x.2),
      b.proposal.first = e ∧ b.proposal.second = h ∧ seatPairOf x b = seatPairOf x a := by
  rcases he with he | he <;> rcases hh with hh | hh
  · exact False.elim (hne (he.trans hh.symm))
  · exact ⟨a, he.symm, hh.symm, rfl⟩
  · exact ⟨a.flip, he.symm, hh.symm, seatPairOf_flip x a⟩
  · exact False.elim (hne (he.trans hh.symm))

/-- Two distinct new edges likewise determine an orientation. -/
theorem orient_two_new (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h)
    (a : RHM.AcceptedSwitch (family x.1 x.2))
    (he : e = a.proposal.newFirst ∨ e = a.proposal.newSecond)
    (hh : h = a.proposal.newFirst ∨ h = a.proposal.newSecond) :
    ∃ b : RHM.AcceptedSwitch (family x.1 x.2),
      b.proposal.newFirst = e ∧ b.proposal.newSecond = h ∧
        seatPairOf x b = seatPairOf x a := by
  rcases he with he | he <;> rcases hh with hh | hh
  · exact False.elim (hne (he.trans hh.symm))
  · exact ⟨a, he.symm, hh.symm, rfl⟩
  · exact ⟨a.flip, he.symm, hh.symm, seatPairOf_flip x a⟩
  · exact False.elim (hne (he.trans hh.symm))

/-- A disappearing edge fixes the old-first orientation; the other changing
edge is then one of the two outputs. -/
theorem orient_old_new (x : SimpleArr n q k r)
    (e h : RHM.Edge n r)
    (a : RHM.AcceptedSwitch (family x.1 x.2))
    (he : e = a.proposal.first ∨ e = a.proposal.second)
    (hh : h = a.proposal.newFirst ∨ h = a.proposal.newSecond) :
    ∃ b : RHM.AcceptedSwitch (family x.1 x.2),
      b.proposal.first = e ∧
      (b.proposal.newFirst = h ∨ b.proposal.newSecond = h) ∧
        seatPairOf x b = seatPairOf x a := by
  rcases he with he | he
  · exact ⟨a, he.symm, hh.imp Eq.symm Eq.symm, rfl⟩
  · exact ⟨a.flip, he.symm, hh.elim (fun h => Or.inr h.symm)
      (fun h => Or.inl h.symm), seatPairOf_flip x a⟩

theorem input_output_mem_fixedMove (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) (B e : RHM.Edge n r)
    (hB : B ∈ inputEdges x t) (he : e ∈ outputEdges x t) :
    t ∈ directFixedInputOutputMoves x B e := by
  let p := proposalFor x t ht
  have hB' : B = p.proposal.first ∨ B = p.proposal.second := by
    rw [inputEdges_of_active x t ht] at hB
    simpa [oldEdges] using hB
  have he' : e = p.proposal.newFirst ∨ e = p.proposal.newSecond := by
    rw [outputEdges_of_active x t ht] at he
    simpa [newEdges] using he
  obtain ⟨b,hb₁,hb₂,hbt⟩ := orient_old_new x B e p hB' he'
  rw [directFixedInputOutputMoves_eq]
  unfold fixedInputOutputMoves
  exact mem_filter.mpr ⟨mem_univ _, ⟨b,hb₁,hb₂,hbt.trans (proposalFor_seatPair x t ht)⟩⟩

theorem two_output_members_move (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x)
    (e h : RHM.Edge n r) (hne : e ≠ h)
    (he : e ∈ outputEdges x t) (hh : h ∈ outputEdges x t) :
    t ∈ twoOutputMoves x e h := by
  let p := proposalFor x t ht
  have he' : e = p.proposal.newFirst ∨ e = p.proposal.newSecond := by
    rw [outputEdges_of_active x t ht] at he
    simpa [newEdges] using he
  have hh' : h = p.proposal.newFirst ∨ h = p.proposal.newSecond := by
    rw [outputEdges_of_active x t ht] at hh
    simpa [newEdges] using hh
  obtain ⟨b,hb₁,hb₂,hbt⟩ := orient_two_new x e h hne p he' hh'
  unfold twoOutputMoves
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ⟨hb₁,hb₂⟩⟩,
    hbt.trans (proposalFor_seatPair x t ht)⟩

private theorem card_pair_inter {α : Type*} [DecidableEq α]
    (e h : α) (hne : e ≠ h) (S : Finset α) :
    ({e,h} ∩ S).card =
      (if e ∈ S then 1 else 0) + (if h ∈ S then 1 else 0) := by
  by_cases he : e ∈ S <;> by_cases hh : h ∈ S <;>
    simp [he, hh, hne, Finset.inter_comm]

/-- Unordered moves for which both edge indicators change. -/
noncomputable def twoEdgesChangeMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => ((e ∈ (family x.1 x.2).val) ≠ (e ∈ a.destination.val)) ∧
      ((h ∈ (family x.1 x.2).val) ≠ (h ∈ a.destination.val)))).image
    (seatPairOf x)

theorem twoEdgesChangeMoves_le_twoInputMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h)
    (he : e ∈ (family x.1 x.2).val) (hh : h ∈ (family x.1 x.2).val) :
    twoEdgesChangeMoves x e h ⊆ twoInputMoves x e h := by
  classical
  intro t ht
  unfold twoEdgesChangeMoves at ht
  obtain ⟨a,ha,hat⟩ := mem_image.mp ht
  have hchg := (mem_filter.mp ha).2
  have hegone : e ∉ a.destination.val := by
    intro hz
    exact hchg.1 (propext (Iff.intro (fun _ => hz) (fun _ => he)))
  have hhgone : h ∉ a.destination.val := by
    intro hz
    exact hchg.2 (propext (Iff.intro (fun _ => hz) (fun _ => hh)))
  have heold := (accepted_removes_iff a e he).mp hegone
  have hhold := (accepted_removes_iff a h hh).mp hhgone
  obtain ⟨b,hb₁,hb₂,hbt⟩ := orient_two_old x e h hne a heold hhold
  unfold twoInputMoves
  apply mem_image.mpr
  refine ⟨b, mem_filter.mpr ⟨mem_univ _, ⟨hb₁,hb₂⟩⟩, ?_⟩
  exact hbt.trans hat

theorem twoEdgesChangeMoves_le_twoOutputMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h)
    (he : e ∉ (family x.1 x.2).val) (hh : h ∉ (family x.1 x.2).val) :
    twoEdgesChangeMoves x e h ⊆ twoOutputMoves x e h := by
  classical
  intro t ht
  unfold twoEdgesChangeMoves at ht
  obtain ⟨a,ha,hat⟩ := mem_image.mp ht
  have hchg := (mem_filter.mp ha).2
  have hem : e ∈ a.destination.val := by
    by_contra hz
    exact hchg.1 (propext (Iff.intro (fun hm => False.elim (he hm))
      (fun hm => False.elim (hz hm))))
  have hhm : h ∈ a.destination.val := by
    by_contra hz
    exact hchg.2 (propext (Iff.intro (fun hm => False.elim (hh hm))
      (fun hm => False.elim (hz hm))))
  obtain ⟨b,hb₁,hb₂,hbt⟩ := orient_two_new x e h hne a
    ((accepted_creates_iff a e he).mp hem)
    ((accepted_creates_iff a h hh).mp hhm)
  unfold twoOutputMoves
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ⟨hb₁,hb₂⟩⟩,
    hbt.trans hat⟩

theorem twoEdgesChangeMoves_le_fixedInputOutputMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r)
    (he : e ∈ (family x.1 x.2).val) (hh : h ∉ (family x.1 x.2).val) :
    twoEdgesChangeMoves x e h ⊆ fixedInputOutputMoves x e h := by
  classical
  intro t ht
  unfold twoEdgesChangeMoves at ht
  obtain ⟨a,ha,hat⟩ := mem_image.mp ht
  have hchg := (mem_filter.mp ha).2
  have hegone : e ∉ a.destination.val := by
    intro hz
    exact hchg.1 (propext (Iff.intro (fun _ => hz) (fun _ => he)))
  have hhm : h ∈ a.destination.val := by
    by_contra hz
    exact hchg.2 (propext (Iff.intro (fun hm => False.elim (hh hm))
      (fun hm => False.elim (hz hm))))
  obtain ⟨b,hb₁,hb₂,hbt⟩ := orient_old_new x e h a
    ((accepted_removes_iff a e he).mp hegone)
    ((accepted_creates_iff a h hh).mp hhm)
  unfold fixedInputOutputMoves
  exact mem_filter.mpr ⟨mem_univ _, ⟨b,hb₁,hb₂,hbt.trans hat⟩⟩

theorem twoEdgesChangeMoves_comm (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) :
    twoEdgesChangeMoves x e h = twoEdgesChangeMoves x h e := by
  unfold twoEdgesChangeMoves
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

/-- Two distinct edge indicators change together on at most `r²+rq`
unordered active seat moves. -/
theorem twoEdgesChangeMoves_card_le (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h) (hr : 2 ≤ r) :
    (twoEdgesChangeMoves x e h).card ≤ r * r + r * q := by
  by_cases he : e ∈ (family x.1 x.2).val
  · by_cases hh : h ∈ (family x.1 x.2).val
    · exact (card_le_card (twoEdgesChangeMoves_le_twoInputMoves x e h hne he hh)).trans
        ((twoInputMoves_card_le x e h).trans (Nat.le_add_right _ _))
    · have hne' : e ≠ h := fun hEq => hh (hEq ▸ he)
      exact (card_le_card (twoEdgesChangeMoves_le_fixedInputOutputMoves x e h he hh)).trans
        ((fixedInputOutputMoves_card_le x e h hr hne').trans (Nat.le_add_left _ _))
  · by_cases hh : h ∈ (family x.1 x.2).val
    · have hne' : h ≠ e := fun hEq => he (hEq ▸ hh)
      rw [twoEdgesChangeMoves_comm]
      exact (card_le_card (twoEdgesChangeMoves_le_fixedInputOutputMoves x h e hh he)).trans
        ((fixedInputOutputMoves_card_le x h e hr hne').trans (Nat.le_add_left _ _))
    · exact (card_le_card (twoEdgesChangeMoves_le_twoOutputMoves x e h hne he hh)).trans
        ((twoOutputMoves_card_le x e h).trans (Nat.le_add_right _ _))

/-- The same change condition stated directly on active unordered seat moves. -/
noncomputable def directTwoEdgesChangeMoves (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun t => RHM.P12S2.Active t x ∧
    ((e ∈ (family x.1 x.2).val) ≠ (e ∈ (RHM.Seats.dest x t).val)) ∧
    ((h ∈ (family x.1 x.2).val) ≠ (h ∈ (RHM.Seats.dest x t).val)))

theorem directTwoEdgesChangeMoves_eq (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) :
    directTwoEdgesChangeMoves x e h = twoEdgesChangeMoves x e h := by
  classical
  ext t
  constructor
  · intro ht
    unfold directTwoEdgesChangeMoves at ht
    have hs := (mem_filter.mp ht).2
    obtain ⟨p,hp,htp⟩ := RHM.Seats.hasProposal x (RHM.Seats.dest x t)
      ⟨t,hs.1,rfl⟩
    unfold twoEdgesChangeMoves
    apply mem_image.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hp] at hs
      exact ⟨hs.2.1, hs.2.2⟩
    · exact htp
  · intro ht
    unfold twoEdgesChangeMoves at ht
    obtain ⟨p,hp,hpt⟩ := mem_image.mp ht
    have hchange := (mem_filter.mp hp).2
    let a := (RHM.Seats.selectedSeats x p).1
    let b := (RHM.Seats.selectedSeats x p).2
    have hreal := RHM.Seats.realizes x a b p rfl
    have hdest : RHM.Seats.dest x t = p.destination := by
      rw [← hpt]
      exact hreal.2
    unfold directTwoEdgesChangeMoves
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [← hpt]; exact hreal.1
    · simpa [hdest] using hchange.1
    · simpa [hdest] using hchange.2

theorem directTwoEdgesChangeMoves_card_le (x : SimpleArr n q k r)
    (e h : RHM.Edge n r) (hne : e ≠ h) (hr : 2 ≤ r) :
    (directTwoEdgesChangeMoves x e h).card ≤ r * r + r * q := by
  rw [directTwoEdgesChangeMoves_eq]
  exact twoEdgesChangeMoves_card_le x e h hne hr

/-- Fixing one old edge leaves at most `r·n·q` ordered proposals: select one
vertex in that edge and one partner token. -/
theorem ordered_first_input_count_le (x : SimpleArr n q k r)
    (B : RHM.Edge n r) :
    Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.first = B} ≤ r * (n * q) := by
  classical
  let T := {a : RHM.AcceptedSwitch (family x.1 x.2) //
    a.proposal.first = B}
  let encode (a : T) : B.val × (Fin n × Fin q) :=
    (⟨a.1.proposal.u, by simpa [a.2] using a.1.proposal.u_mem⟩,
      x.1.symm (RHM.Seats.selectedSeats x a.1).2)
  have hinj : Function.Injective encode := by
    intro a b hab
    have hu : a.1.proposal.u = b.1.proposal.u :=
      congrArg (fun z : B.val × (Fin n × Fin q) => z.1.1) hab
    have hp : (RHM.Seats.selectedSeats x a.1).2 =
        (RHM.Seats.selectedSeats x b.1).2 := by
      apply x.1.symm.injective
      exact congrArg (fun z : B.val × (Fin n × Fin q) => z.2) hab
    have hs : a.1.proposal.second = b.1.proposal.second := by
      calc
        a.1.proposal.second = blockEdge x.1 x.2
            (RHM.Seats.selectedSeats x a.1).2.1 :=
              (RHM.Seats.selectedSeats_second_edge x a.1).symm
        _ = blockEdge x.1 x.2 (RHM.Seats.selectedSeats x b.1).2.1 := by rw [hp]
        _ = b.1.proposal.second := RHM.Seats.selectedSeats_second_edge x b.1
    have hv : a.1.proposal.v = b.1.proposal.v := by
      calc
        a.1.proposal.v = vertexAt x.1 (RHM.Seats.selectedSeats x a.1).2.1
            (RHM.Seats.selectedSeats x a.1).2.2 :=
              (RHM.Seats.selectedSeats_second_vertex x a.1).symm
        _ = vertexAt x.1 (RHM.Seats.selectedSeats x b.1).2.1
            (RHM.Seats.selectedSeats x b.1).2.2 := by rw [hp]
        _ = b.1.proposal.v := RHM.Seats.selectedSeats_second_vertex x b.1
    apply Subtype.ext
    apply RHM.AcceptedSwitch.key_injective
    simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
    exact ⟨a.2.trans b.2.symm, hs, hu, hv⟩
  change Fintype.card T ≤ r * (n * q)
  calc
    Fintype.card T ≤ Fintype.card (B.val × (Fin n × Fin q)) :=
      Fintype.card_le_of_injective encode hinj
    _ = r * (n * q) := by simp [B.property]

/-- Unordered active moves deleting a specified old edge, represented by the
accepted proposal whose first input is that edge. -/
noncomputable def firstInputMoves (x : SimpleArr n q k r) (B : RHM.Edge n r) :
    Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.first = B)).image
    (fun a => s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2))

theorem firstInputMoves_card_le (x : SimpleArr n q k r) (B : RHM.Edge n r) :
    (firstInputMoves x B).card ≤ r * (n * q) := by
  classical
  calc
    (firstInputMoves x B).card ≤
        ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
          (fun a => a.proposal.first = B)).card := by
            unfold firstInputMoves
            exact card_image_le
    _ ≤ r * (n * q) := by
          simpa [Fintype.card_subtype] using ordered_first_input_count_le x B

/-- Fixing the first new edge leaves at most `r·n·q` ordered proposals.
The incoming vertex lies in the new edge; the outgoing vertex and partner
token determine the rest of the proposal. -/
theorem ordered_new_first_count_le (x : SimpleArr n q k r)
    (e : RHM.Edge n r) :
    Fintype.card {a : RHM.AcceptedSwitch (family x.1 x.2) //
      a.proposal.newFirst = e} ≤ r * (n * q) := by
  classical
  let T := {a : RHM.AcceptedSwitch (family x.1 x.2) //
    a.proposal.newFirst = e}
  have htoken (a : T) :
      (x.1.symm (RHM.Seats.selectedSeats x a.1).2).1 = a.1.proposal.v := by
    simpa [vertexAt] using RHM.Seats.selectedSeats_second_vertex x a.1
  let encode (a : T) : e.val × (Fin n × Fin q) :=
    (⟨a.1.proposal.v, by
      have hm : a.1.proposal.v ∈ a.1.proposal.newFirst.val := by
        simp [RHM.OrientedSwitch.newFirst, RHM.replaceVertex]
      simpa [a.2] using hm⟩,
      (a.1.proposal.u, (x.1.symm (RHM.Seats.selectedSeats x a.1).2).2))
  have hinj : Function.Injective encode := by
    intro a b hab
    have hv : a.1.proposal.v = b.1.proposal.v :=
      congrArg (fun z : e.val × (Fin n × Fin q) => z.1.1) hab
    have hu : a.1.proposal.u = b.1.proposal.u :=
      congrArg (fun z : e.val × (Fin n × Fin q) => z.2.1) hab
    have hj : (x.1.symm (RHM.Seats.selectedSeats x a.1).2).2 =
        (x.1.symm (RHM.Seats.selectedSeats x b.1).2).2 :=
      congrArg (fun z : e.val × (Fin n × Fin q) => z.2.2) hab
    have hp : (RHM.Seats.selectedSeats x a.1).2 =
        (RHM.Seats.selectedSeats x b.1).2 := by
      apply x.1.symm.injective
      exact Prod.ext ((htoken a).trans (hv.trans (htoken b).symm)) hj
    have hf : a.1.proposal.first = b.1.proposal.first := by
      apply Subtype.ext
      calc
        a.1.proposal.first.val = RHM.replaceVertex e a.1.proposal.v
            a.1.proposal.u := by
              simpa [a.2] using (RHM.OrientedSwitch.newFirst_reverse a.1.proposal).symm
        _ = RHM.replaceVertex e b.1.proposal.v b.1.proposal.u := by rw [hv, hu]
        _ = b.1.proposal.first.val := by
              simpa [b.2] using RHM.OrientedSwitch.newFirst_reverse b.1.proposal
    have hs : a.1.proposal.second = b.1.proposal.second := by
      calc
        a.1.proposal.second = blockEdge x.1 x.2
            (RHM.Seats.selectedSeats x a.1).2.1 :=
              (RHM.Seats.selectedSeats_second_edge x a.1).symm
        _ = blockEdge x.1 x.2 (RHM.Seats.selectedSeats x b.1).2.1 := by rw [hp]
        _ = b.1.proposal.second := RHM.Seats.selectedSeats_second_edge x b.1
    apply Subtype.ext
    apply RHM.AcceptedSwitch.key_injective
    simp only [RHM.AcceptedSwitch.key, Prod.mk.injEq]
    exact ⟨hf, hs, hu, hv⟩
  change Fintype.card T ≤ r * (n * q)
  calc
    Fintype.card T ≤ Fintype.card (e.val × (Fin n × Fin q)) :=
      Fintype.card_le_of_injective encode hinj
    _ = r * (n * q) := by simp [e.property]

/-- Unordered active moves creating a specified new edge, oriented so that the
edge is the first output. -/
noncomputable def newFirstOutputMoves (x : SimpleArr n q k r) (e : RHM.Edge n r) :
    Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
    (fun a => a.proposal.newFirst = e)).image
    (fun a => s((RHM.Seats.selectedSeats x a).1, (RHM.Seats.selectedSeats x a).2))

theorem newFirstOutputMoves_card_le (x : SimpleArr n q k r) (e : RHM.Edge n r) :
    (newFirstOutputMoves x e).card ≤ r * (n * q) := by
  classical
  calc
    (newFirstOutputMoves x e).card ≤
        ((univ : Finset (RHM.AcceptedSwitch (family x.1 x.2))).filter
          (fun a => a.proposal.newFirst = e)).card := by
            unfold newFirstOutputMoves
            exact card_image_le
    _ ≤ r * (n * q) := by
          simpa [Fintype.card_subtype] using ordered_new_first_count_le x e

theorem old_edge_in_firstInputMoves (x : SimpleArr n q k r)
    (p : RHM.AcceptedSwitch (family x.1 x.2)) (B : RHM.Edge n r)
    (h : B = p.proposal.first ∨ B = p.proposal.second) :
    seatPairOf x p ∈ firstInputMoves x B := by
  classical
  unfold firstInputMoves
  rcases h with h | h
  · exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h.symm⟩, rfl⟩
  · exact mem_image.mpr ⟨p.flip, mem_filter.mpr ⟨mem_univ _, h.symm⟩,
      seatPairOf_flip x p⟩

theorem new_edge_in_newFirstOutputMoves (x : SimpleArr n q k r)
    (p : RHM.AcceptedSwitch (family x.1 x.2)) (e : RHM.Edge n r)
    (h : e = p.proposal.newFirst ∨ e = p.proposal.newSecond) :
    seatPairOf x p ∈ newFirstOutputMoves x e := by
  classical
  unfold newFirstOutputMoves
  rcases h with h | h
  · exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h.symm⟩, rfl⟩
  · exact mem_image.mpr ⟨p.flip, mem_filter.mpr ⟨mem_univ _, h.symm⟩,
      seatPairOf_flip x p⟩

/-- Direct state-indicator formulation of deleting one specified edge. -/
noncomputable def directRemovedMoves (x : SimpleArr n q k r)
    (e : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun t => RHM.P12S2.Active t x ∧
    e ∈ (family x.1 x.2).val ∧ e ∉ (RHM.Seats.dest x t).val)

/-- Direct state-indicator formulation of creating one specified edge. -/
noncomputable def directCreatedMoves (x : SimpleArr n q k r)
    (e : RHM.Edge n r) : Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun t => RHM.P12S2.Active t x ∧
    e ∉ (family x.1 x.2).val ∧ e ∈ (RHM.Seats.dest x t).val)

theorem directRemovedMoves_card_le (x : SimpleArr n q k r)
    (e : RHM.Edge n r) : (directRemovedMoves x e).card ≤ r * (n * q) := by
  classical
  have hsub : directRemovedMoves x e ⊆ firstInputMoves x e := by
    intro t ht
    unfold directRemovedMoves at ht
    obtain ⟨_,ha,he,hgone⟩ := mem_filter.mp ht
    obtain ⟨p,hp,htp⟩ := RHM.Seats.hasProposal x (RHM.Seats.dest x t)
      ⟨t,ha,rfl⟩
    have hgone' : e ∉ p.destination.val := by simpa [hp] using hgone
    have hold := (accepted_removes_iff p e he).mp hgone'
    change seatPairOf x p = t at htp
    exact htp ▸ old_edge_in_firstInputMoves x p e hold
  exact (card_le_card hsub).trans (firstInputMoves_card_le x e)

theorem directCreatedMoves_card_le (x : SimpleArr n q k r)
    (e : RHM.Edge n r) : (directCreatedMoves x e).card ≤ r * (n * q) := by
  classical
  have hsub : directCreatedMoves x e ⊆ newFirstOutputMoves x e := by
    intro t ht
    unfold directCreatedMoves at ht
    obtain ⟨_,ha,he,hnew⟩ := mem_filter.mp ht
    obtain ⟨p,hp,htp⟩ := RHM.Seats.hasProposal x (RHM.Seats.dest x t)
      ⟨t,ha,rfl⟩
    have hnew' : e ∈ p.destination.val := by simpa [hp] using hnew
    have hcreated := (accepted_creates_iff p e he).mp hnew'
    change seatPairOf x p = t at htp
    exact htp ▸ new_edge_in_newFirstOutputMoves x p e hcreated
  exact (card_le_card hsub).trans (newFirstOutputMoves_card_le x e)

/-- Four forbidden edge incidences account for at most `4rN` unordered moves,
where `N = n q`. This is the counting part of the `L_t` deletion estimate. -/
theorem four_edge_incidence_count_le (x : SimpleArr n q k r)
    (B C e h : RHM.Edge n r) :
    ((firstInputMoves x B ∪ firstInputMoves x C) ∪
      (newFirstOutputMoves x e ∪ newFirstOutputMoves x h)).card ≤
      4 * r * (n * q) := by
  have h₁ := firstInputMoves_card_le x B
  have h₂ := firstInputMoves_card_le x C
  have h₃ := newFirstOutputMoves_card_le x e
  have h₄ := newFirstOutputMoves_card_le x h
  have hu₁ := card_union_le (firstInputMoves x B) (firstInputMoves x C)
  have hu₂ := card_union_le (newFirstOutputMoves x e) (newFirstOutputMoves x h)
  have hu := card_union_le (firstInputMoves x B ∪ firstInputMoves x C)
    (newFirstOutputMoves x e ∪ newFirstOutputMoves x h)
  nlinarith

/-- `C-B` for two active seat moves: `C` counts common outputs; for disjoint
input blocks, one failed-square coefficient is removed. -/
noncomputable def outputExcess (x : SimpleArr n q k r)
    (t s : RHM.Seats.SeatPair (k := k) (r := r)) : ℕ :=
  if Disjoint (inputEdges x t) (inputEdges x s) then
    (outputEdges x t ∩ outputEdges x s).card - 1
  else (outputEdges x t ∩ outputEdges x s).card

theorem outputExcess_symmetric (x : SimpleArr n q k r)
    (t s : RHM.Seats.SeatPair (k := k) (r := r)) :
    outputExcess x t s = outputExcess x s t := by
  unfold outputExcess
  rw [Finset.inter_comm]
  by_cases hd : Disjoint (inputEdges x t) (inputEdges x s)
  · simp [hd, hd.symm]
  · simp [hd, (disjoint_comm.not.mp hd)]

/-- One row's five counting bins: one identical-output bin and four
input/output incidence bins. -/
noncomputable def excessCharge (x : SimpleArr n q k r)
    (B C e h : RHM.Edge n r)
    (s : RHM.Seats.SeatPair (k := k) (r := r)) : ℕ :=
  (if s ∈ twoOutputMoves x e h then 1 else 0) +
  (if s ∈ directFixedInputOutputMoves x B e then 1 else 0) +
  (if s ∈ directFixedInputOutputMoves x B h then 1 else 0) +
  (if s ∈ directFixedInputOutputMoves x C e then 1 else 0) +
  (if s ∈ directFixedInputOutputMoves x C h then 1 else 0)

private theorem active_of_output_mem (x : SimpleArr n q k r)
    (s : RHM.Seats.SeatPair (k := k) (r := r))
    (e : RHM.Edge n r) (he : e ∈ outputEdges x s) :
    RHM.P12S2.Active s x := by
  by_contra hs
  have hz : outputEdges x s = ∅ := by simp [outputEdges, hs]
  have hm : e ∈ (∅ : Finset (RHM.Edge n r)) := hz ▸ he
  exact not_mem_empty e hm

private theorem active_of_input_mem (x : SimpleArr n q k r)
    (s : RHM.Seats.SeatPair (k := k) (r := r))
    (e : RHM.Edge n r) (he : e ∈ inputEdges x s) :
    RHM.P12S2.Active s x := by
  by_contra hs
  have hz : inputEdges x s = ∅ := by simp [inputEdges, hs]
  have hm : e ∈ (∅ : Finset (RHM.Edge n r)) := hz ▸ he
  exact not_mem_empty e hm

theorem outputExcess_le_charge (x : SimpleArr n q k r)
    (t s : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) :
    outputExcess x t s ≤
      excessCharge x (proposalFor x t ht).proposal.first
        (proposalFor x t ht).proposal.second
        (proposalFor x t ht).proposal.newFirst
        (proposalFor x t ht).proposal.newSecond s := by
  classical
  let p := proposalFor x t ht
  let B := p.proposal.first
  let C := p.proposal.second
  let e := p.proposal.newFirst
  let h := p.proposal.newSecond
  have hO : outputEdges x t = {e,h} := outputEdges_of_active x t ht
  have hI : inputEdges x t = {B,C} := inputEdges_of_active x t ht
  have hne : e ≠ h := p.proposal.newEdges_ne
  have hc : (outputEdges x t ∩ outputEdges x s).card =
      (if e ∈ outputEdges x s then 1 else 0) +
      (if h ∈ outputEdges x s then 1 else 0) := by
    rw [hO]
    exact card_pair_inter e h hne _
  change outputExcess x t s ≤ excessCharge x B C e h s
  by_cases hd : Disjoint (inputEdges x t) (inputEdges x s)
  · by_cases he : e ∈ outputEdges x s
    · by_cases hh : h ∈ outputEdges x s
      · have hs := active_of_output_mem x s e he
        have hD := two_output_members_move x s hs e h hne he hh
        have hcharge : 1 ≤ excessCharge x B C e h s := by
          simp only [excessCharge, if_pos hD]
          omega
        simp only [outputExcess, if_pos hd, hc, he, hh, if_true, if_false]
        omega
      · simp only [outputExcess, if_pos hd, hc, he, hh, if_true, if_false]
        omega
    · by_cases hh : h ∈ outputEdges x s
      · simp only [outputExcess, if_pos hd, hc, he, hh, if_true, if_false]
        omega
      · simp only [outputExcess, if_pos hd, hc, he, hh, if_true, if_false]
        omega
  · obtain ⟨D,hDt,hDs⟩ := Finset.not_disjoint_iff.mp hd
    rw [hI] at hDt
    have hs := active_of_input_mem x s D hDs
    have hB : D = B ∨ D = C := by simpa using hDt
    rcases hB with rfl | rfl
    · have hBe : (if e ∈ outputEdges x s then 1 else 0) ≤
          (if s ∈ directFixedInputOutputMoves x B e then 1 else 0) := by
        by_cases he : e ∈ outputEdges x s
        · simp [he, input_output_mem_fixedMove x s hs B e hDs he]
        · simp [he]
      have hBh : (if h ∈ outputEdges x s then 1 else 0) ≤
          (if s ∈ directFixedInputOutputMoves x B h then 1 else 0) := by
        by_cases hh : h ∈ outputEdges x s
        · simp [hh, input_output_mem_fixedMove x s hs B h hDs hh]
        · simp [hh]
      simp only [outputExcess, if_neg hd, hc]
      unfold excessCharge
      omega

    · have hCe : (if e ∈ outputEdges x s then 1 else 0) ≤
          (if s ∈ directFixedInputOutputMoves x C e then 1 else 0) := by
        by_cases he : e ∈ outputEdges x s
        · simp [he, input_output_mem_fixedMove x s hs C e hDs he]
        · simp [he]
      have hCh : (if h ∈ outputEdges x s then 1 else 0) ≤
          (if s ∈ directFixedInputOutputMoves x C h then 1 else 0) := by
        by_cases hh : h ∈ outputEdges x s
        · simp [hh, input_output_mem_fixedMove x s hs C h hDs hh]
        · simp [hh]
      simp only [outputExcess, if_neg hd, hc]
      unfold excessCharge
      omega

private theorem sum_membership_indicator {T : Type*} [Fintype T] [DecidableEq T]
    (A : Finset T) :
    (∑ t : T, if t ∈ A then 1 else 0) = A.card := by
  simp

theorem excessCharge_sum (x : SimpleArr n q k r)
    (B C e h : RHM.Edge n r) :
    (∑ s : RHM.Seats.SeatPair (k := k) (r := r), excessCharge x B C e h s) =
      (twoOutputMoves x e h).card +
      (directFixedInputOutputMoves x B e).card +
      (directFixedInputOutputMoves x B h).card +
      (directFixedInputOutputMoves x C e).card +
      (directFixedInputOutputMoves x C h).card := by
  classical
  simp only [excessCharge, sum_add_distrib, sum_membership_indicator]

/-- Concrete excess row bound for every active unordered seat move. -/
theorem outputExcess_rowSum_active (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) (hr : 2 ≤ r) :
    (∑ s : RHM.Seats.SeatPair (k := k) (r := r), outputExcess x t s) ≤
      2 + r * r + 4 * r * q := by
  classical
  let p := proposalFor x t ht
  let B := p.proposal.first
  let C := p.proposal.second
  let e := p.proposal.newFirst
  let h := p.proposal.newSecond
  have hBe : B ≠ e := by
    intro heq
    change p.proposal.first = p.proposal.newFirst at heq
    exact p.first_absent (heq ▸ p.proposal.first_mem)
  have hBh : B ≠ h := by
    intro heq
    change p.proposal.first = p.proposal.newSecond at heq
    exact p.second_absent (heq ▸ p.proposal.first_mem)
  have hCe : C ≠ e := by
    intro heq
    change p.proposal.second = p.proposal.newFirst at heq
    exact p.first_absent (heq ▸ p.proposal.second_mem)
  have hCh : C ≠ h := by
    intro heq
    change p.proposal.second = p.proposal.newSecond at heq
    exact p.second_absent (heq ▸ p.proposal.second_mem)
  have hsum : (∑ s : RHM.Seats.SeatPair (k := k) (r := r),
      outputExcess x t s) ≤ ∑ s, excessCharge x B C e h s := by
    apply sum_le_sum
    intro s _
    exact outputExcess_le_charge x t s ht
  rw [excessCharge_sum x B C e h] at hsum
  have h₀ := twoOutputMoves_card_le x e h
  have h₁ := directFixedInputOutputMoves_card_le x B e hr hBe
  have h₂ := directFixedInputOutputMoves_card_le x B h hr hBh
  have h₃ := directFixedInputOutputMoves_card_le x C e hr hCe
  have h₄ := directFixedInputOutputMoves_card_le x C h hr hCh
  nlinarith

theorem outputExcess_rowSum (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r)) (hr : 2 ≤ r) :
    (∑ s : RHM.Seats.SeatPair (k := k) (r := r), outputExcess x t s) ≤
      2 + r * r + 4 * r * q := by
  classical
  by_cases ht : RHM.P12S2.Active t x
  · exact outputExcess_rowSum_active x t ht hr
  · have hz : outputEdges x t = ∅ := by simp [outputEdges, ht]
    simp [outputExcess, hz]


/-- For two concrete seat swaps, every active move omitted by `L_t` belongs
to one of the four edge-incidence sets. -/
theorem deleted_pair_mem_four (x : SimpleArr n q k r)
    (a b c d : RHM.P12S1.Seat k r)
    (ht : RHM.P12S2.Active s(c,d) x)
    (hs : RHM.P12S2.Active s(a,b) x)
    (hdel : ¬ RHM.Seats.eligible x s(c,d) s(a,b)) :
    s(a,b) ∈
      ((firstInputMoves x (RHM.Seats.edgeAt x c.1) ∪
        firstInputMoves x (RHM.Seats.edgeAt x d.1)) ∪
       (newFirstOutputMoves x (RHM.Seats.accepted x c d ht).proposal.newFirst ∪
        newFirstOutputMoves x (RHM.Seats.accepted x c d ht).proposal.newSecond)) := by
  classical
  let p := RHM.Seats.accepted x c d ht
  let q₀ := RHM.Seats.accepted x a b hs
  by_contra hmem
  simp only [mem_union, not_or] at hmem
  have hq : seatPairOf x q₀ = s(a,b) := by
    simp [seatPairOf, q₀, RHM.Seats.recovered]
  have h₁₁ : p.proposal.first ≠ q₀.proposal.first := by
    intro h
    exact hmem.1.1 (hq ▸ old_edge_in_firstInputMoves x q₀ p.proposal.first (Or.inl h))
  have h₁₂ : p.proposal.first ≠ q₀.proposal.second := by
    intro h
    exact hmem.1.1 (hq ▸ old_edge_in_firstInputMoves x q₀ p.proposal.first (Or.inr h))
  have h₂₁ : p.proposal.second ≠ q₀.proposal.first := by
    intro h
    exact hmem.1.2 (hq ▸ old_edge_in_firstInputMoves x q₀ p.proposal.second (Or.inl h))
  have h₂₂ : p.proposal.second ≠ q₀.proposal.second := by
    intro h
    exact hmem.1.2 (hq ▸ old_edge_in_firstInputMoves x q₀ p.proposal.second (Or.inr h))
  have h₃₁ : p.proposal.newFirst ≠ q₀.proposal.newFirst := by
    intro h
    exact hmem.2.1 (hq ▸ new_edge_in_newFirstOutputMoves x q₀ p.proposal.newFirst
      (Or.inl h))
  have h₃₂ : p.proposal.newFirst ≠ q₀.proposal.newSecond := by
    intro h
    exact hmem.2.1 (hq ▸ new_edge_in_newFirstOutputMoves x q₀ p.proposal.newFirst
      (Or.inr h))
  have h₄₁ : p.proposal.newSecond ≠ q₀.proposal.newFirst := by
    intro h
    exact hmem.2.2 (hq ▸ new_edge_in_newFirstOutputMoves x q₀ p.proposal.newSecond
      (Or.inl h))
  have h₄₂ : p.proposal.newSecond ≠ q₀.proposal.newSecond := by
    intro h
    exact hmem.2.2 (hq ▸ new_edge_in_newFirstOutputMoves x q₀ p.proposal.newSecond
      (Or.inr h))
  have hca : c.1 ≠ a.1 := fun h => h₁₁ (congrArg (blockEdge x.1 x.2) h)
  have hcb : c.1 ≠ b.1 := fun h => h₁₂ (congrArg (blockEdge x.1 x.2) h)
  have hda : d.1 ≠ a.1 := fun h => h₂₁ (congrArg (blockEdge x.1 x.2) h)
  have hdb : d.1 ≠ b.1 := fun h => h₂₂ (congrArg (blockEdge x.1 x.2) h)
  apply hdel
  exact ⟨ht, hs, blocks_disjoint_of_four_ne a b c d hca hcb hda hdb,
    active_after_other_swap x a b c d hs ht hca hcb hda hdb h₃₁ h₃₂ h₄₁ h₄₂⟩

/-- Active moves removed from the `L_t` neighborhood. -/
noncomputable def deletedMoves (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r)) :
    Finset (RHM.Seats.SeatPair (k := k) (r := r)) := by
  classical
  exact univ.filter (fun s => RHM.P12S2.Active s x ∧ ¬ RHM.Seats.eligible x t s)

/-- The actual restricted Laplacian deletes at most `4rN` active moves. -/
theorem restricted_deleted_count (x : SimpleArr n q k r)
    (t : RHM.Seats.SeatPair (k := k) (r := r))
    (ht : RHM.P12S2.Active t x) :
    (deletedMoves x t).card ≤ 4 * r * (n * q) := by
  classical
  induction t using Sym2.inductionOn with
  | _ c d =>
    let p := RHM.Seats.accepted x c d ht
    have hsub : deletedMoves x s(c,d) ⊆
        ((firstInputMoves x (RHM.Seats.edgeAt x c.1) ∪
          firstInputMoves x (RHM.Seats.edgeAt x d.1)) ∪
         (newFirstOutputMoves x p.proposal.newFirst ∪
          newFirstOutputMoves x p.proposal.newSecond)) := by
      intro s hs
      unfold deletedMoves at hs
      have hsd := (mem_filter.mp hs).2
      induction s using Sym2.inductionOn with
      | _ a b =>
        exact deleted_pair_mem_four x a b c d ht hsd.1 hsd.2
    exact (card_le_card hsub).trans
      (four_edge_incidence_count_le x (RHM.Seats.edgeAt x c.1)
        (RHM.Seats.edgeAt x d.1) p.proposal.newFirst p.proposal.newSecond)

/-- A symmetric nonnegative excess matrix is controlled by its row bound. -/
theorem excess_quadratic_abs_le {T : Type*} [Fintype T]
    (E : T → T → ℝ) (g : T → ℝ) (K : ℝ)
    (hsym : ∀ t s, E t s = E s t) (hnonneg : ∀ t s, 0 ≤ E t s)
    (hrow : ∀ t, ∑ s, E t s ≤ K) :
    |∑ t, ∑ s, E t s * g t * g s| ≤ K * ∑ t, g t ^ 2 := by
  have hpoint (t s : T) : |E t s * g t * g s| ≤
      E t s * (g t ^ 2 + g s ^ 2) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hnonneg t s)]
    have h : |g t| * |g s| ≤ (g t ^ 2 + g s ^ 2) / 2 := by
      nlinarith [sq_nonneg (|g t| - |g s|), sq_abs (g t), sq_abs (g s)]
    calc
      E t s * |g t| * |g s| = E t s * (|g t| * |g s|) := by ring
      _ ≤ E t s * ((g t ^ 2 + g s ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h (hnonneg t s)
      _ = E t s * (g t ^ 2 + g s ^ 2) / 2 := by ring
  calc
    |∑ t, ∑ s, E t s * g t * g s| ≤
        ∑ t, ∑ s, E t s * (g t ^ 2 + g s ^ 2) / 2 := by
          apply le_trans (Finset.abs_sum_le_sum_abs _ _)
          apply sum_le_sum
          intro t _
          apply le_trans (Finset.abs_sum_le_sum_abs _ _)
          exact sum_le_sum (fun s _ => hpoint t s)
    _ = ∑ t, (∑ s, E t s) * g t ^ 2 := by
          have hswap : (∑ t, ∑ s, E t s * g s ^ 2) =
              ∑ t, ∑ s, E t s * g t ^ 2 := by
            rw [sum_comm]
            exact sum_congr rfl (fun t _ => sum_congr rfl (fun s _ => by rw [hsym]))
          simp_rw [mul_add, add_div, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
          rw [hswap]
          simp_rw [Finset.sum_mul]
          simp only [← Finset.sum_mul]
          ring
    _ ≤ K * ∑ t, g t ^ 2 := by
          rw [mul_sum]
          exact sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hrow t) (sq_nonneg _))

/-- The concrete excess matrix contributes at most the explicit row constant
to a quadratic form, with no assumptions on the gradient vector. -/
theorem outputExcess_quadratic_abs_le (x : SimpleArr n q k r)
    (g : RHM.Seats.SeatPair (k := k) (r := r) → ℝ)
    (hr : 2 ≤ r) :
    |∑ t : RHM.Seats.SeatPair (k := k) (r := r),
      ∑ s : RHM.Seats.SeatPair (k := k) (r := r),
        (outputExcess x t s : ℝ) * g t * g s| ≤
      (2 + (r : ℝ) * r + 4 * r * q) * ∑ t, g t ^ 2 := by
  apply excess_quadratic_abs_le
  · intro t s
    exact_mod_cast outputExcess_symmetric x t s
  · intro t s
    positivity
  · intro t
    exact_mod_cast outputExcess_rowSum x t hr

end RHM.Counts
