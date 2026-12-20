import RHM.Chain

/-! Normalization by legal switches and lifting child paths. The local
combinatorial switch existence is supplied as an explicit hypothesis. -/
namespace RHM

open Relation

/-- Degree of vertex `i` in the link at `x`. -/
def linkDegree {n r d : ℕ} (x i : Fin n) (h : State n r d) : ℕ :=
  (h.val.filter (fun e => x ∈ e.val ∧ i ∈ e.val)).card

/-- Positive link-degree excess over a prescribed target. -/
def linkExcess {n r d : ℕ} (x : Fin n) (target : Fin n → ℕ)
    (h : State n r d) : ℕ :=
  ∑ i : Fin n, (linkDegree x i h - target i)

/-- One legal two-edge switch in the parent state graph. -/
def LegalStep {n r d : ℕ} (h k : State n r d) : Prop :=
  ∃ a : AcceptedSwitch h, a.destination = k

/-- A witness property for the target allocation. The parent obtains this
from the width-one inequalities and the residual-neighbor argument. -/
def HasDescendingSwitch {n r d : ℕ} (x : Fin n) (target : Fin n → ℕ) : Prop :=
  ∀ h : State n r d, 0 < linkExcess x target h →
    ∃ a : AcceptedSwitch h,
      linkExcess x target a.destination + 1 = linkExcess x target h

theorem descending_legal_step {n r d : ℕ} {x : Fin n} {target : Fin n → ℕ}
    (hw : HasDescendingSwitch (r := r) (d := d) x target) (h : State n r d)
    (hp : 0 < linkExcess x target h) :
    ∃ k, LegalStep h k ∧
      linkExcess x target k + 1 = linkExcess x target h := by
  obtain ⟨a, ha⟩ := hw h hp
  exact ⟨a.destination, ⟨a, rfl⟩, ha⟩

/-- Repeated descent reaches zero excess. -/
theorem normalize_link {n r d : ℕ} {x : Fin n} {target : Fin n → ℕ}
    (hw : HasDescendingSwitch (r := r) (d := d) x target) (h : State n r d) :
    ∃ k, Relation.ReflTransGen LegalStep h k ∧
      linkExcess x target k = 0 := by
  let E : State n r d → ℕ := linkExcess x target
  have aux : ∀ m (h : State n r d), E h = m →
      ∃ k, Relation.ReflTransGen LegalStep h k ∧ E k = 0 := by
    intro m
    induction m with
    | zero =>
        intro h hh
        exact ⟨h, .refl, hh⟩
    | succ m ih =>
        intro h hh
        have hp : 0 < linkExcess x target h := by simp [E, hh]
        obtain ⟨k, hstep, hdrop⟩ := descending_legal_step hw h hp
        have hk : E k = m := by
          dsimp [E] at hh ⊢
          omega
        obtain ⟨z, hpz, hz⟩ := ih k hk
        exact ⟨z, (Relation.ReflTransGen.single hstep).trans hpz, hz⟩
  exact aux (E h) h rfl

/-- A child path lifts whenever each child step has a parent legal step.
The two concrete child embeddings are supplied by the parent induction. -/
theorem lift_child_path {C : Type*} (childStep : C → C → Prop)
    {n r d : ℕ} (embed : C → State n r d)
    (liftStep : ∀ {u v}, childStep u v → LegalStep (embed u) (embed v))
    {u v : C} (p : Relation.ReflTransGen childStep u v) :
    Relation.ReflTransGen LegalStep (embed u) (embed v) := by
  induction p with
  | refl => exact .refl
  | tail p step ih => exact ih.tail (liftStep step)

end RHM
