import RHM.Parts.P11S3.Descent

namespace RHM
open Finset
variable {n r d : ℕ}

theorem linkDegree_total (h : State n r d) (x : Fin n) :
    ∑ w, linkDegree x w h = d * r := by
  unfold linkDegree
  simp_rw [← filter_filter, card_filter]
  rw [sum_comm]
  simp [sum_ite, show ∀ e : Edge n r, e.val.card = r from fun e => e.property,
    h.property]

theorem avoid_add_link (h : State n r d) (x w : Fin n) :
    ((h.val.filter (fun e => x ∉ e.val)).filter (fun e => w ∈ e.val)).card +
      linkDegree x w h = d := by
  rw [add_comm]
  refine Eq.trans ?_ (h.property w)
  simpa only [filter_filter, linkDegree, and_comm] using
    filter_card_add_filter_neg_card_eq_card (s := h.val.filter (fun e => w ∈ e.val))
      (fun e => x ∈ e.val)

theorem linkExcess_drop_of_balance {h k : State n r d} {x i j : Fin n}
    {a : Fin n → ℕ} (hi : a i < linkDegree x i h) (hj : linkDegree x j h < a j)
    (hb : ∀ w, linkDegree x w k + (if w = i then 1 else 0) =
      linkDegree x w h + (if w = j then 1 else 0)) :
    linkExcess x a k + 1 = linkExcess x a h := by
  have hij : i ≠ j := by rintro rfl; omega
  exact excess_sum_drop (fun w => linkDegree x w h) (fun w => linkDegree x w k)
    a i j hij hi hj hb

theorem normalize_link_exact (x : Fin n) (a : Fin n → ℕ)
    (hs : ∑ w, a w = d * r) (hw : HasDescendingSwitch (r := r) (d := d) x a)
    (h : State n r d) :
    ∃ k, Relation.ReflTransGen LegalStep h k ∧ ∀ w, linkDegree x w k = a w := by
  obtain ⟨k, path, hz⟩ := normalize_link hw h
  refine ⟨k, path, ?_⟩
  have le (w : Fin n) : linkDegree x w k ≤ a w :=
    Nat.sub_eq_zero_iff_le.mp (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
      |>.mp hz w (mem_univ w))
  intro w
  by_contra ne
  have lt := sum_lt_sum (s := univ) (fun i _ => le i)
    ⟨w, mem_univ w, lt_of_le_of_ne (le w) ne⟩
  rw [linkDegree_total, hs] at lt
  exact lt_irrefl _ lt

/-- For a regular parent the avoiding degrees are complementary, so a
single width condition on the target away from the split vertex suffices. -/
theorem descending_of_width (x : Fin n) (a : Fin n → ℕ)
    (hx : a x = d) (hs : ∑ w, a w = d * r)
    (width : ∀ i j, x ≠ i → x ≠ j → a j ≤ a i + 1) :
    HasDescendingSwitch (r := r) (d := d) x a := by
  intro h hp
  obtain ⟨i, j, hi, hj, _⟩ := excess_deficit_vertices (fun w => linkDegree x w h) a
    ((linkDegree_total h x).trans hs.symm) hp
  have self : linkDegree x x h = d := by simp [linkDegree, h.property]
  have xi : x ≠ i := by rintro rfl; omega
  have xj : x ≠ j := by rintro rfl; omega
  have gap : linkDegree x j h < linkDegree x i h := by
    have := width i j xi xj
    omega
  have ai := avoid_add_link h x i
  have aj := avoid_add_link h x j
  obtain ⟨b, hu, hv, he, hf⟩ := splitSwitch_of_split_degree_gt h x i j xi xj
    (by simpa only [filter_filter, linkDegree] using gap) (by omega)
  refine ⟨b, linkExcess_drop_of_balance hi hj ?_⟩
  intro w
  simpa only [hu, hv] using linkDegree_switch_balance b x he hf
    (by rw [hu]; exact xi) (by rw [hv]; exact xj) w

theorem normalize_regular_link (h : State n r d) (x : Fin n) (a : Fin n → ℕ)
    (hx : a x = d) (hs : ∑ w, a w = d * r)
    (width : ∀ i j, x ≠ i → x ≠ j → a j ≤ a i + 1) :
    ∃ k, Relation.ReflTransGen LegalStep h k ∧ ∀ w, linkDegree x w k = a w :=
  normalize_link_exact x a hs (descending_of_width x a hx hs width) h

end RHM
