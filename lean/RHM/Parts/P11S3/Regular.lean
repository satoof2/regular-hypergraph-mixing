import RHM.Parts.P11S3.Diameter

namespace RHM
open Finset Family
variable {n r d : ℕ}

theorem raw_on (h : State n r d) : On univ r (rawEdges h) := by
  intro e he
  obtain ⟨f,_,rfl⟩ := mem_image.mp he
  exact ⟨subset_univ _,f.property⟩

theorem raw_deg (h : State n r d) (i : Fin n) : deg (rawEdges h) i = d := by
  unfold deg rawEdges
  rw [filter_image,card_image_of_injective _ Subtype.val_injective]
  exact h.property i

theorem raw_card (h : State n r d) : (rawEdges h).card = h.val.card :=
  card_image_of_injective _ Subtype.val_injective

/-- A counted path of accepted switches, including the dense case. -/
theorem regular_switch_diameter (hr : 0 < r) (h k : State n r d) :
    ∃ m, SwitchPath LegalStep h m k ∧
      m ≤ r*(r-1)*min h.val.card (n.choose r - h.val.card) := by
  by_cases hn : 0 < n
  · let x : Fin n := ⟨0,hn⟩
    have eq : deg (rawEdges h) = deg (rawEdges k) := by funext i; simp [raw_deg]
    obtain ⟨m,p,bd⟩ := Family.prescribed_diameter (x := x) hr (raw_on h) (raw_on k)
      eq
      (by intro i _ j _; simp [raw_deg])
    obtain ⟨l,q,e⟩ := p.realize h
    have lk : l = k := by
      apply Subtype.ext
      ext z
      have hz := Finset.ext_iff.mp e z.val
      simpa [rawEdges, Subtype.val_injective.eq_iff] using hz
    subst l
    exact ⟨m,q,by simpa [raw_card] using bd⟩
  · have eq := states_eq_of_card_le_one h k hr (by
      rw [state_edge_count h hr, Nat.eq_zero_of_not_pos hn]
      simp)
    subst k
    exact ⟨0,.nil,Nat.zero_le _⟩

theorem constant_of_switch_invariant (hr : 0 < r)
    {α : Type*} (f : State n r d → α)
    (inv : ∀ h (a : AcceptedSwitch h), f h = f a.destination)
    (h k : State n r d) : f h = f k := by
  obtain ⟨_,p,bd⟩ := regular_switch_diameter hr h k
  clear bd
  induction p with
  | nil => rfl
  | snoc _ step ih =>
    obtain ⟨a,rfl⟩ := step
    exact ih.trans (inv _ a)

/-- The unscaled sum counts each accepted orientation separately. -/
theorem constant_of_zero_switch_energy (hr : 0 < r) (f : State n r d → ℝ)
    (hz : (∑ h : State n r d, ∑ a : AcceptedSwitch h, (f h - f a.destination)^2) = 0)
    (h k : State n r d) : f h = f k := by
  apply constant_of_switch_invariant hr f _ h k
  intro u a
  have hu := (sum_eq_zero_iff_of_nonneg
    (fun u _ => sum_nonneg (fun a _ => sq_nonneg _))).mp hz u (mem_univ _)
  have ha := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp hu a (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)

end RHM
