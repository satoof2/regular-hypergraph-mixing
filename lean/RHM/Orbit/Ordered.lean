import RHM.Orbit.Cross

namespace RHM.Orbit
open P12S1 Finset Classical
variable {n q k r : ℕ}

private theorem inside (U : SeatTriple k r) (g : Seat k r → ℝ) :
    ∑ i, g (tripleEmbedding U i) =
      ∑ a, if a ∈ U.val then g a else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  exact (tripleEmbedding_range U ▸
    (sum_image (f := g) (s := univ) (tripleEmbedding U).injective.injOn).symm :
    ∑ i, g (tripleEmbedding U i) = ∑ a ∈ U.val, g a)

def covers (U : SeatTriple k r) (a b c : Seat k r) : Prop :=
  a ∈ U.val ∧ b ∈ U.val ∧ c ∈ U.val ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem covers_unique {U V : SeatTriple k r} {a b c : Seat k r}
    (h : covers U a b c) (j : covers V a b c) : U = V := by
  obtain ⟨ha,hb,hc,ab,ac,bc⟩ := h
  apply Subtype.ext
  apply triple_unique_of_union (t := {a,b}) (s := {a,c}) _ U.property V.property
  · simp [insert_subset_iff,ha,hb]
  · simp [insert_subset_iff,ha,hc]
  · simp [insert_subset_iff,j.1,j.2.1]
  · simp [insert_subset_iff,j.1,j.2.2.1]
  · have he : ({a,b} ∪ {a,c} : Finset _) = {a,b,c} := by
      ext d
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [he]
    simp [ab,ac,bc]

def good (x : Arr n q k r) (a b c : Seat k r) : Prop :=
  ∃ U : SeatTriple k r, covers U a b c ∧ completeArrangement (tripleEmbedding U) x

private theorem expandCross (U : SeatTriple k r) (x : Arr n q k r)
    (f : State n r q → ℝ) :
    (if completeArrangement (tripleEmbedding U) x then crossAt (tripleEmbedding U) f x else 0) =
    ∑ a, ∑ b, ∑ c, if covers U a b c ∧ completeArrangement (tripleEmbedding U) x
      then gradientOnArr f x s(a,b) * gradientOnArr f x s(a,c) else 0 := by
  let g (a b c : Seat k r) := if a ≠ b ∧ a ≠ c ∧ b ≠ c then
    gradientOnArr f x s(a,b) * gradientOnArr f x s(a,c) else 0
  have e : crossAt (tripleEmbedding U) f x =
      ∑ i, ∑ j, ∑ l, g (tripleEmbedding U i) (tripleEmbedding U j) (tripleEmbedding U l) := by
    simp [crossAt,g]
  rw [e]
  let d := tripleEmbedding U
  rw [inside U (fun a => ∑ j, ∑ l, g a (d j) (d l))]
  have mid (a : Seat k r) := inside U (fun b => ∑ l, g a b (d l))
  have last (a b : Seat k r) := inside U (g a b)
  dsimp only [d] at mid ⊢
  simp_rw [mid, last]
  simp only [ite_sum_zero]

  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  unfold covers g
  split_ifs <;> first | rfl | tauto


noncomputable def ordered (x : Arr n q k r) (f : State n r q → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if good x a b c then
    gradientOnArr f x s(a,b) * gradientOnArr f x s(a,c) else 0

theorem raw_ordered (f : State n r q → ℝ) :
    rawT6 (k := k) f = ∑ x : Arr n q k r, ordered x f := by
  rw [rawT6_eq_unordered_cross, sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [expandCross]
  unfold ordered
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases h : good x a b c
  · rw [if_pos h]
    obtain ⟨U,hu⟩ := h
    rw [sum_eq_single U, if_pos hu]
    · intro V _ hv
      exact if_neg fun j => hv (covers_unique j.1 hu.1)
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun U _ => if_neg fun j => h ⟨U,j⟩


private theorem restrictSum (g : Arr n q k r → ℝ)
    (hz : ∀ x, ¬ IsSimple x → g x = 0) :
    ∑ x, g x = ∑ x : SimpleArr n q k r, g x.val := by
  rw [← sum_subtype (univ.filter IsSimple) (by intro x; simp) g]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  split
  · rfl
  · exact hz x ‹_›

noncomputable def T₆ (f : State n r q → ℝ) : ℝ :=
  mean fun x : SimpleArr n q k r =>
    ∑ a, ∑ b, ∑ c, if good x.val a b c then Seats.u f x a b * Seats.u f x a c else 0

theorem meanT6_eq (f : State n r q → ℝ) :
    meanT6 (k := k) f = T₆ (k := k) f := by
  unfold meanT6 T₆ mean
  rw [raw_ordered, restrictSum (fun x : Arr n q k r => ordered x f)]
  · congr 1
    apply sum_congr rfl
    intro x _
    simp [ordered, gradientOnArr, x.property, Seats.u]
  · intro x hx
    simp [ordered, gradientOnArr,hx]

theorem T₆_lower (f : State n r q → ℝ) :
    mean (fun x : SimpleArr n q k r => ∑ t,
      Seats.gradient f t x ^ 2 * (completeThirdSeatCount x.val t : ℝ)) / 2 ≤
      T₆ (k := k) f := by
  have h := half_count_le_rawT6 (k := k) f
  let g := fun x : Arr n q k r => ∑ t,
    gradientOnArr f x t ^ 2 * (completeThirdSeatCount x t : ℝ)
  have e := restrictSum g (by intro x hx; simp [g,gradientOnArr,hx])
  change (∑ x, g x) / 2 ≤ _ at h
  rw [e] at h
  simp only [g,gradientOnArr,dif_pos (Subtype.property _)] at h
  rw [← meanT6_eq, meanT6,mean,div_right_comm]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end RHM.Orbit
