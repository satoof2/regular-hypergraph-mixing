import RHM.Chain
import RHM.Parts.P12S1

/-! Recovering the unique block and seat selected by an accepted proposal. -/
namespace RHM.Seats

open RHM P12S1

variable {n q k r : ℕ} (x : SimpleArr n q k r)

private def fiberPoint : P12S1.Fiber n q k r (P12S1.family x.1 x.2) :=
  ⟨x, rfl⟩

/-- The numbered block carrying an edge of the fixed arrangement's family. -/
noncomputable def blockOfEdge
    (e : (P12S1.family x.1 x.2).val) : Fin k :=
  (P12S1.blockLabel (fiberPoint x)).symm e

theorem blockOfEdge_spec (e : (P12S1.family x.1 x.2).val) :
    P12S1.blockEdge x.1 x.2 (blockOfEdge x e) = e.1 :=
  P12S1.blockEdge_symm (fiberPoint x) e

theorem blockOfEdge_unique (e : (P12S1.family x.1 x.2).val)
    (b : Fin k) (hb : P12S1.blockEdge x.1 x.2 b = e.1) :
    b = blockOfEdge x e := by
  apply P12S1.blockEdge_injective x.2
  exact hb.trans (blockOfEdge_spec x e).symm

/-- The unique seat in an edge's block occupied by the selected vertex. -/
noncomputable def seatOfVertex
    (e : (P12S1.family x.1 x.2).val) (v : e.1.val) : Fin r :=
  (P12S1.seatLabel (fiberPoint x) e).symm v

theorem seatOfVertex_spec (e : (P12S1.family x.1 x.2).val) (v : e.1.val) :
    P12S1.vertexAt x.1 (blockOfEdge x e) (seatOfVertex x e v) = v.1 := by
  have h := (P12S1.seatLabel (fiberPoint x) e).apply_symm_apply v
  exact congrArg Subtype.val h

theorem seatOfVertex_unique (e : (P12S1.family x.1 x.2).val) (v : e.1.val)
    (i : Fin r) (hi : P12S1.vertexAt x.1 (blockOfEdge x e) i = v.1) :
    i = seatOfVertex x e v := by
  apply x.2.1 (blockOfEdge x e)
  exact hi.trans (seatOfVertex_spec x e v).symm

/-- The two seats selected by an ordered accepted proposal. -/
noncomputable def selectedSeats
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    (Fin k × Fin r) × (Fin k × Fin r) :=
  let p := a.proposal
  let e₁ : (P12S1.family x.1 x.2).val := ⟨p.first, p.first_mem⟩
  let e₂ : (P12S1.family x.1 x.2).val := ⟨p.second, p.second_mem⟩
  ((blockOfEdge x e₁, seatOfVertex x e₁ ⟨p.u, p.u_mem⟩),
   (blockOfEdge x e₂, seatOfVertex x e₂ ⟨p.v, p.v_mem⟩))

theorem selectedSeats_blocks_ne
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    (selectedSeats x a).1.1 ≠ (selectedSeats x a).2.1 := by
  intro h
  have he := congrArg (P12S1.blockEdge x.1 x.2) h
  exact a.proposal.distinct (by
    simpa only [selectedSeats, blockOfEdge_spec] using he)

theorem selectedSeats_first_edge
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    P12S1.blockEdge x.1 x.2 (selectedSeats x a).1.1 = a.proposal.first := by
  exact blockOfEdge_spec x ⟨a.proposal.first, a.proposal.first_mem⟩

theorem selectedSeats_second_edge
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    P12S1.blockEdge x.1 x.2 (selectedSeats x a).2.1 = a.proposal.second := by
  exact blockOfEdge_spec x ⟨a.proposal.second, a.proposal.second_mem⟩

theorem selectedSeats_first_vertex
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    P12S1.vertexAt x.1 (selectedSeats x a).1.1 (selectedSeats x a).1.2 =
      a.proposal.u := by
  exact seatOfVertex_spec x ⟨a.proposal.first, a.proposal.first_mem⟩
    ⟨a.proposal.u, a.proposal.u_mem⟩

theorem selectedSeats_second_vertex
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    P12S1.vertexAt x.1 (selectedSeats x a).2.1 (selectedSeats x a).2.2 =
      a.proposal.v := by
  exact seatOfVertex_spec x ⟨a.proposal.second, a.proposal.second_mem⟩
    ⟨a.proposal.v, a.proposal.v_mem⟩

/-- An ordered accepted proposal is uniquely determined by its two recovered seats. -/
theorem selectedSeats_injective :
    Function.Injective (selectedSeats x) := by
  intro a b h
  apply AcceptedSwitch.key_injective
  simp only [AcceptedSwitch.key, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← selectedSeats_first_edge x a, ← selectedSeats_first_edge x b]
    exact congrArg (fun p => P12S1.blockEdge x.1 x.2 p.1.1) h
  · rw [← selectedSeats_second_edge x a, ← selectedSeats_second_edge x b]
    exact congrArg (fun p => P12S1.blockEdge x.1 x.2 p.2.1) h
  · rw [← selectedSeats_first_vertex x a, ← selectedSeats_first_vertex x b]
    exact congrArg (fun p => P12S1.vertexAt x.1 p.1.1 p.1.2) h
  · rw [← selectedSeats_second_vertex x a, ← selectedSeats_second_vertex x b]
    exact congrArg (fun p => P12S1.vertexAt x.1 p.2.1 p.2.2) h

theorem selectedSeats_flip
    (a : AcceptedSwitch (P12S1.family x.1 x.2)) :
    selectedSeats x a.flip = (selectedSeats x a).swap := by
  rfl

end RHM.Seats
