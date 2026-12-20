import RHM.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# RHM-10-2: the number of proposals

`main.tex`, "States and transitions" and "Which clock is running?": a proposal
is an unordered pair of distinct edges together with one selected vertex in
each, so there are `choose(m,2) r²` of them and each has probability
`1/(2 choose(m,2) r²)` in the lazy chain.

`proposalEquiv` identifies `Proposal n r d h` (from `RHM.Basic`) with the
choice of a two-element subset of `h` and of a vertex in each chosen edge.
`card_proposal` gives `choose m 2 * r ^ 2` with `m = h.val.card`, and
`card_orderedSeatPairs` counts the ordered encodings
`(e, f, u, v)` with `e ≠ f` in `h`, `u ∈ e`, `v ∈ f` as `m(m-1)r²`.
No hypothesis on `d` is used; `m = nd/r` is a separate double count.
-/
namespace RHM

open Finset

variable {n r d : ℕ}

/-- An unordered pair of distinct edges of `h` with a selected vertex in each. -/
abbrev EdgePairChoice (h : State n r d) :=
  Σ E : {t : Finset (Edge n r) // t ∈ h.val.powersetCard 2},
    ((e : E.1) → {v : Fin n // v ∈ e.1.val})

namespace EdgePairChoice

variable {h : State n r d}

/-- The seats `(e, g e)` of a choice. -/
def seats (x : EdgePairChoice h) : Finset (Edge n r × Fin n) :=
  x.1.1.attach.image (fun e => (e.1, (x.2 e).1))

theorem mem_seats {x : EdgePairChoice h} {a : Edge n r × Fin n} :
    a ∈ x.seats ↔ ∃ e : x.1.1, (e.1, (x.2 e).1) = a := by
  simp [seats]

theorem seats_image_fst (x : EdgePairChoice h) : x.seats.image Prod.fst = x.1.1 := by
  ext e
  simp only [mem_image, mem_seats]
  constructor
  · rintro ⟨a, ⟨e', rfl⟩, rfl⟩
    exact e'.2
  · intro he
    exact ⟨_, ⟨⟨e, he⟩, rfl⟩, rfl⟩

theorem card_seats (x : EdgePairChoice h) : x.seats.card = 2 := by
  have hx := (mem_powersetCard.1 x.1.2).2
  rw [seats, card_image_of_injective, card_attach, hx]
  intro e e' hee
  exact Subtype.ext (congrArg Prod.fst hee)

/-- The proposal determined by a choice. -/
def toProposal (x : EdgePairChoice h) : Proposal n r d h :=
  ⟨x.seats, x.card_seats,
    by
      intro a ha
      obtain ⟨e, rfl⟩ := mem_seats.1 ha
      exact ⟨(mem_powersetCard.1 x.1.2).1 e.2, (x.2 e).2⟩,
    by
      intro a ha b hb hab
      obtain ⟨e, rfl⟩ := mem_seats.1 ha
      obtain ⟨e', rfl⟩ := mem_seats.1 hb
      have : e = e' := Subtype.ext hab
      subst this
      rfl⟩

theorem toProposal_injective : Function.Injective (toProposal (h := h)) := by
  rintro ⟨⟨E, hE⟩, g⟩ ⟨⟨E', hE'⟩, g'⟩ hxy
  have hs : seats ⟨⟨E, hE⟩, g⟩ = seats ⟨⟨E', hE'⟩, g'⟩ := congrArg Subtype.val hxy
  have hEE : E = E' := by
    have := congrArg (Finset.image Prod.fst) hs
    rwa [seats_image_fst, seats_image_fst] at this
  subst hEE
  have hgg : g = g' := by
    funext e
    have hm : (e.1, (g e).1) ∈ seats ⟨⟨E, hE⟩, g⟩ := mem_seats.2 ⟨e, rfl⟩
    rw [hs] at hm
    obtain ⟨e', he'⟩ := mem_seats.1 hm
    have hee : e' = e := Subtype.ext (congrArg Prod.fst he')
    subst hee
    exact Subtype.ext (congrArg Prod.snd he').symm
  subst hgg
  rfl

/-- The selected vertex of an edge occurring in a proposal. -/
theorem exists_seat (s : Proposal n r d h) {e : Edge n r}
    (he : e ∈ s.1.image Prod.fst) : ∃ v : Fin n, (e, v) ∈ s.1 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 he
  exact ⟨a.2, ha⟩

theorem toProposal_surjective : Function.Surjective (toProposal (h := h)) := by
  classical
  intro s
  obtain ⟨hcard, hmem, huniq⟩ := s.2
  have hinj : Set.InjOn Prod.fst (s.1 : Set (Edge n r × Fin n)) :=
    fun a ha b hb hab => huniq a ha b hb hab
  have hE : s.1.image Prod.fst ∈ h.val.powersetCard 2 := by
    refine mem_powersetCard.2 ⟨?_, ?_⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      exact (hmem a ha).1
    · rw [card_image_of_injOn hinj, hcard]
  let g : (e : (s.1.image Prod.fst : Finset (Edge n r))) → {v : Fin n // v ∈ e.1.val} :=
    fun e => ⟨(exists_seat s e.2).choose,
      (hmem _ (exists_seat s e.2).choose_spec).2⟩
  refine ⟨⟨⟨_, hE⟩, g⟩, Subtype.ext ?_⟩
  ext ⟨e, v⟩
  rw [toProposal, mem_seats]
  constructor
  · rintro ⟨e', he'⟩
    have hspec := (exists_seat s e'.2).choose_spec
    simpa [g] using he' ▸ hspec
  · intro hev
    have he : e ∈ s.1.image Prod.fst := mem_image.2 ⟨_, hev, rfl⟩
    refine ⟨⟨e, he⟩, ?_⟩
    have hspec := (exists_seat s he).choose_spec
    have := huniq _ hspec _ hev rfl
    simpa [g] using this

end EdgePairChoice

/-- Proposals are unordered pairs of distinct edges of `h` with one
selected vertex in each edge. -/
noncomputable def proposalEquiv (h : State n r d) : EdgePairChoice h ≃ Proposal n r d h :=
  Equiv.ofBijective EdgePairChoice.toProposal
    ⟨EdgePairChoice.toProposal_injective, EdgePairChoice.toProposal_surjective⟩

theorem card_edgePairChoice (h : State n r d) :
    Fintype.card (EdgePairChoice h) = Nat.choose h.val.card 2 * r ^ 2 := by
  rw [Fintype.card_sigma]
  have hterm : ∀ E : {t : Finset (Edge n r) // t ∈ h.val.powersetCard 2},
      Fintype.card ((e : E.1) → {v : Fin n // v ∈ e.1.val}) = r ^ 2 := by
    intro E
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe, Edge]
    have : ∀ e : E.1, e.1.val.card = r := fun e => e.1.2
    simp only [this, prod_const, card_univ, Fintype.card_coe,
      (mem_powersetCard.1 E.2).2]
  simp only [hterm, sum_const, card_univ, Fintype.card_coe, card_powersetCard, smul_eq_mul]

/-- `RHM.Basic` provides no `Fintype` instance for `Proposal`; this one is
transported along `proposalEquiv`. `card_proposal` holds for any instance. -/
noncomputable instance instFintypeProposal (h : State n r d) : Fintype (Proposal n r d h) :=
  Fintype.ofEquiv _ (proposalEquiv h)

/-- The paper's count of proposals: `choose(m,2) r²` with `m = |h|`. -/
theorem natCard_proposal (h : State n r d) :
    Nat.card (Proposal n r d h) = Nat.choose h.val.card 2 * r ^ 2 := by
  rw [← Nat.card_congr (proposalEquiv h), Nat.card_eq_fintype_card, card_edgePairChoice]

/-- The same count for any `Fintype` instance on `Proposal n r d h`. -/
theorem card_proposal (h : State n r d) [Fintype (Proposal n r d h)] :
    Fintype.card (Proposal n r d h) = Nat.choose h.val.card 2 * r ^ 2 := by
  rw [← Nat.card_eq_fintype_card, natCard_proposal]

/-- Ordered encodings `(e, f, u, v)` of proposals: `e ≠ f` in `h`,
`u ∈ e`, `v ∈ f`. These are the tuples on which `orderedMove` in
`RHM.Chain` can return `some`; legality is not imposed. -/
def orderedSeatPairs (h : State n r d) : Finset (Edge n r × Edge n r × Fin n × Fin n) :=
  univ.filter (fun p => p.1 ∈ h.val ∧ p.2.1 ∈ h.val ∧ p.1 ≠ p.2.1 ∧
    p.2.2.1 ∈ p.1.val ∧ p.2.2.2 ∈ p.2.1.val)

theorem mem_orderedSeatPairs {h : State n r d} {p : Edge n r × Edge n r × Fin n × Fin n} :
    p ∈ orderedSeatPairs h ↔ p.1 ∈ h.val ∧ p.2.1 ∈ h.val ∧ p.1 ≠ p.2.1 ∧
      p.2.2.1 ∈ p.1.val ∧ p.2.2.2 ∈ p.2.1.val := by
  simp [orderedSeatPairs]

theorem orderedSeatPairs_eq (h : State n r d) :
    orderedSeatPairs h = h.val.offDiag.biUnion (fun ef =>
      (ef.1.val ×ˢ ef.2.val).map ⟨fun uv => (ef.1, ef.2, uv.1, uv.2),
        fun a b hab => by simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2.2.1 hab.2.2.2⟩) := by
  ext ⟨e, f, u, v⟩
  simp only [mem_orderedSeatPairs, mem_biUnion, mem_offDiag, mem_map, mem_product,
    Function.Embedding.coeFn_mk, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨he, hf, hef, hu, hv⟩
    exact ⟨e, f, ⟨he, hf, hef⟩, u, v, ⟨hu, hv⟩, rfl, rfl, rfl, rfl⟩
  · rintro ⟨e', f', ⟨he, hf, hef⟩, u', v', ⟨hu, hv⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨he, hf, hef, hu, hv⟩

/-- `m(m-1)r²` ordered encodings, with `m = |h|`. -/
theorem card_orderedSeatPairs (h : State n r d) :
    (orderedSeatPairs h).card = h.val.card * (h.val.card - 1) * r ^ 2 := by
  rw [orderedSeatPairs_eq, card_biUnion]
  · have hterm : ∀ ef ∈ h.val.offDiag,
        ((ef.1.val ×ˢ ef.2.val).map ⟨fun uv => (ef.1, ef.2, uv.1, uv.2),
          fun a b hab => by
            simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2.2.1 hab.2.2.2⟩).card
          = r ^ 2 := by
      intro ef _
      rw [card_map, card_product, ef.1.2, ef.2.2, sq]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, offDiag_card, Nat.mul_sub_one]
  · intro x _ y _ hxy
    rw [Function.onFun, disjoint_left]
    intro p hpx hpy
    simp only [mem_map, mem_product, Function.Embedding.coeFn_mk] at hpx hpy
    obtain ⟨a, _, rfl⟩ := hpx
    obtain ⟨b, _, hb⟩ := hpy
    simp only [Prod.mk.injEq] at hb
    exact hxy (Prod.ext hb.1.symm hb.2.1.symm)

/-- Each proposal has exactly two ordered encodings. -/
theorem card_orderedSeatPairs_eq_two_mul (h : State n r d) :
    (orderedSeatPairs h).card = 2 * Nat.card (Proposal n r d h) := by
  rw [card_orderedSeatPairs, natCard_proposal, Nat.choose_two_right, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

end RHM
