import RHM.Parts.P11S3.Lift
import RHM.Parts.P11S3.Normalize
import RHM.Parts.P11S1

namespace RHM
open Finset
variable {n r d : ℕ}

theorem SwitchPath.reverseLegal {h k : State n r d} {m : ℕ}
    (p : SwitchPath LegalStep h m k) : SwitchPath LegalStep k m h := by
  induction p with
  | nil => exact .nil
  | snoc _ step ih =>
    obtain ⟨a, rfl⟩ := step
    have back : LegalStep a.destination _ := ⟨a.reverse, a.reverse_destination⟩
    rw [Nat.add_comm]
    exact (SwitchPath.snoc .nil back).append ih

theorem linkExcess_bound (h : State n r d) (x : Fin n) (a : Fin n → ℕ)
    (hx : a x = d) : linkExcess x a h ≤ (r-1)*d := by
  have self : linkDegree x x h = d := by simp [linkDegree, h.property]
  have pt (w : Fin n) :
      linkDegree x w h - a w + (if w = x then d else 0) ≤ linkDegree x w h := by
    by_cases hw : w = x
    · simp [hw, self, hx]
    · simp [hw]
  have total := sum_le_sum (s := univ) (fun w _ => pt w)
  rw [sum_add_distrib, linkDegree_total] at total
  simp only [sum_ite_eq', mem_univ, if_true] at total
  unfold linkExcess
  rw [Nat.sub_mul, one_mul, Nat.mul_comm r d]
  omega

theorem normalize_counted (h : State n r d) (x : Fin n) (a : Fin n → ℕ)
    (hx : a x = d) (hs : ∑ w, a w = d * r)
    (width : ∀ i j, x ≠ i → x ≠ j → a j ≤ a i + 1) :
    ∃ k, SwitchPath LegalStep h (linkExcess x a h) k ∧ ∀ w, linkDegree x w k = a w := by
  suffices ∀ m (u : State n r d), linkExcess x a u = m →
      ∃ k, SwitchPath LegalStep u m k ∧ ∀ w, linkDegree x w k = a w from
    this _ h rfl
  intro m
  induction m with
  | zero =>
    intro u hz
    refine ⟨u, .nil, ?_⟩
    have le (w : Fin n) : linkDegree x w u ≤ a w :=
      Nat.sub_eq_zero_iff_le.mp (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
        |>.mp hz w (mem_univ w))
    intro w
    by_contra ne
    have lt := sum_lt_sum (s := univ) (fun i _ => le i)
      ⟨w, mem_univ w, lt_of_le_of_ne (le w) ne⟩
    rw [linkDegree_total, hs] at lt
    exact lt_irrefl _ lt
  | succ m ih =>
    intro u hu
    obtain ⟨v, step, drop⟩ := descending_legal_step (descending_of_width x a hx hs width) u
      (by omega)
    obtain ⟨k, path, eq⟩ := ih v (by omega)
    refine ⟨k, ?_, eq⟩
    rw [Nat.add_comm]
    exact (SwitchPath.snoc .nil step).append path

/-- The two recursive hypotheses are needed only on normalized endpoints. -/
theorem regular_parent_bound (h k : State n r d) (x : Fin n) (a : Fin n → ℕ)
    (hx : a x = d) (hs : ∑ w, a w = d * r)
    (width : ∀ i j, x ≠ i → x ≠ j → a j ≤ a i + 1)
    (children : ∀ u v : State n r d, (∀ w, linkDegree x w u = a w) →
      (∀ w, linkDegree x w v = a w) →
      ∃ s t, SwitchPath FamilyStep (linkChild x (rawEdges u)) s (linkChild x (rawEdges v)) ∧
        SwitchPath FamilyStep (avoidChild x (rawEdges u)) t (avoidChild x (rawEdges v)) ∧
        s ≤ (r-1)*(r-2)*d ∧ t ≤ r*(r-1)*(h.val.card-d)) :
    ∃ m, SwitchPath LegalStep h m k ∧ m ≤ r*(r-1)*h.val.card := by
  obtain ⟨u, pu, eu⟩ := normalize_counted h x a hx hs width
  obtain ⟨v, pv, ev⟩ := normalize_counted k x a hx hs width
  obtain ⟨s, t, p, q, bs, bt⟩ := children u v eu ev
  refine ⟨_, (pu.append (lift_child_switch_paths x p q)).append pv.reverseLegal, ?_⟩
  have hd : d ≤ h.val.card := (h.property x).symm.le.trans (card_filter_le _ _)
  have bh := linkExcess_bound h x a hx
  have bk := linkExcess_bound k x a hx
  have cost := diameter_cost_sum' (r := r) hd
  rw [mul_assoc 2, two_mul] at cost
  omega

end RHM
