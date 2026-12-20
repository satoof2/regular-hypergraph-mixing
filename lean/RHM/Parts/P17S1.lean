import RHM.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# RHM-17-1: exclusive links and the symmetry of `h`

`main.tex`, Section "Codegrees and rooted patterns" (L205-220 at 7f61b43).
For distinct vertices `i, j`, `h_{ij}` counts the `(r-1)`-sets `A` outside
`i, j` with `iA` an edge and `jA` not an edge. The paper states
"Regularity gives `h_{ij} = h_{ji}`" and, for `i ∈ I`, `j ∉ I`,
`∑_{A ∈ 𝒟_i, B ∈ 𝒟_j} (1_{I-i ⊆ A} - 1_{I-i ⊆ B}) = h_{ij}(Y_I - Y_{I-i+j})`.

Everything is first proved for an arbitrary finite family `S` of `r`-sets,
then specialized to `RHM.State` through `edgeSets`. Only the degree condition of
`State` is used. The identification of the exchanges below with the proposals
of the chain (`RHM.Chain`) is left to the parent ticket.
-/
namespace RHM
namespace P17S1

open Finset

section Family
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(r-1)`-sets avoiding `i` and `j`. -/
def residuals (r : ℕ) (i j : α) : Finset (Finset α) :=
  powersetCard (r - 1) ((univ.erase i).erase j)

/-- The paper's `𝒟_i` for the pair `i, j`: residual sets `A` with `iA ∈ S`, `jA ∉ S`. -/
def exclusiveLinks (S : Finset (Finset α)) (r : ℕ) (i j : α) : Finset (Finset α) :=
  (residuals r i j).filter (fun A => insert i A ∈ S ∧ insert j A ∉ S)

/-- Residual sets `A` with both `iA` and `jA` in `S`. -/
def commonLinks (S : Finset (Finset α)) (r : ℕ) (i j : α) : Finset (Finset α) :=
  (residuals r i j).filter (fun A => insert i A ∈ S ∧ insert j A ∈ S)

/-- `h_{ij}`. -/
def hLink (S : Finset (Finset α)) (r : ℕ) (i j : α) : ℕ := (exclusiveLinks S r i j).card

/-- `Y_I`: the number of members of `S` containing `I` (no normalization). -/
def edgeCount (S : Finset (Finset α)) (I : Finset α) : ℕ := (S.filter (fun e => I ⊆ e)).card

/-- The family after replacing `e, f` by `a, b`. -/
def swapFamily (S : Finset (Finset α)) (e f a b : Finset α) : Finset (Finset α) :=
  insert a (insert b ((S.erase e).erase f))

theorem residuals_comm (r : ℕ) (i j : α) : residuals r i j = residuals r j i := by
  simp [residuals, Finset.erase_right_comm]

theorem commonLinks_comm (S : Finset (Finset α)) (r : ℕ) (i j : α) :
    commonLinks S r i j = commonLinks S r j i := by
  unfold commonLinks
  rw [residuals_comm]
  ext A
  simp only [mem_filter]
  tauto

theorem mem_residuals {r : ℕ} {i j : α} {A : Finset α} :
    A ∈ residuals r i j ↔ i ∉ A ∧ j ∉ A ∧ A.card = r - 1 := by
  simp only [residuals, mem_powersetCard]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨fun h => ?_, fun h => ?_, hc⟩
    · have := hs h; simp at this
    · have := hs h; simp at this
  · rintro ⟨hi, hj, hc⟩
    refine ⟨fun x hx => ?_, hc⟩
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun h => hj (h ▸ hx), fun h => hi (h ▸ hx)⟩

/-- Members containing `iJ` but not `j` correspond to residual sets `A ⊇ J` with `iA ∈ S`. -/
theorem card_filter_insert_not_mem {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} {J : Finset α} (hij : i ≠ j) (hiJ : i ∉ J) :
    (S.filter (fun e => insert i J ⊆ e ∧ j ∉ e)).card =
      ((residuals r i j).filter (fun A => insert i A ∈ S ∧ J ⊆ A)).card := by
  symm
  refine card_nbij' (fun A => insert i A) (fun e => e.erase i) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter] at hA ⊢
    obtain ⟨hres, hmem, hJ⟩ := hA
    obtain ⟨-, hjA, -⟩ := mem_residuals.mp hres
    refine ⟨hmem, insert_subset_insert i hJ, ?_⟩
    simp [hjA, Ne.symm hij]
  · intro e he
    simp only [mem_filter] at he ⊢
    obtain ⟨hmem, hsub, hje⟩ := he
    have hie : i ∈ e := hsub (mem_insert_self i J)
    refine ⟨mem_residuals.mpr ⟨by simp, by simp [hje], ?_⟩, ?_, ?_⟩
    · rw [card_erase_of_mem hie, hS e hmem]
    · rw [insert_erase hie]; exact hmem
    · intro x hx
      exact mem_erase.mpr ⟨fun h => hiJ (h ▸ hx), hsub (mem_insert_of_mem hx)⟩
  · intro A hA
    simp only [mem_filter] at hA
    exact erase_insert (mem_residuals.mp hA.1).1
  · intro e he
    simp only [mem_filter] at he
    exact insert_erase (he.2.1 (mem_insert_self i J))

/-- The splitting `Y_{J+i} = Y_{J+i+j} + #(common ⊇ J) + #(exclusive ⊇ J)`. -/
theorem edgeCount_split {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} {J : Finset α}
    (hij : i ≠ j) (hiJ : i ∉ J) :
    edgeCount S (insert i J) =
      edgeCount S (insert i (insert j J)) +
        ((commonLinks S r i j).filter (fun A => J ⊆ A)).card +
        ((exclusiveLinks S r i j).filter (fun A => J ⊆ A)).card := by
  unfold edgeCount
  have h1 := filter_card_add_filter_neg_card_eq_card (s := S.filter (fun e => insert i J ⊆ e))
    (fun e => j ∈ e)
  rw [filter_filter, filter_filter] at h1
  have hin : S.filter (fun e => insert i J ⊆ e ∧ j ∈ e) =
      S.filter (fun e => insert i (insert j J) ⊆ e) := by
    ext e
    simp only [mem_filter, insert_subset_iff]
    tauto
  rw [hin, card_filter_insert_not_mem hS hij hiJ] at h1
  have h2 := filter_card_add_filter_neg_card_eq_card
    (s := (residuals r i j).filter (fun A => insert i A ∈ S ∧ J ⊆ A))
    (fun A => insert j A ∈ S)
  rw [filter_filter, filter_filter] at h2
  have hc : (residuals r i j).filter (fun A => (insert i A ∈ S ∧ J ⊆ A) ∧ insert j A ∈ S) =
      (commonLinks S r i j).filter (fun A => J ⊆ A) := by
    ext A; simp only [commonLinks, mem_filter]; tauto
  have he : (residuals r i j).filter (fun A => (insert i A ∈ S ∧ J ⊆ A) ∧ insert j A ∉ S) =
      (exclusiveLinks S r i j).filter (fun A => J ⊆ A) := by
    ext A; simp only [exclusiveLinks, mem_filter]; tauto
  rw [hc, he] at h2
  omega

/-- `Y_{J+i} - Y_{J+j} = #(𝒟_i ⊇ J) - #(𝒟_j ⊇ J)` for `i, j ∉ J`. -/
theorem edgeCount_sub_eq {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} {J : Finset α}
    (hij : i ≠ j) (hiJ : i ∉ J) (hjJ : j ∉ J) :
    (edgeCount S (insert i J) : ℤ) - edgeCount S (insert j J) =
      ((exclusiveLinks S r i j).filter (fun A => J ⊆ A)).card -
        ((exclusiveLinks S r j i).filter (fun A => J ⊆ A)).card := by
  have h1 := edgeCount_split (r := r) hS hij hiJ
  have h2 := edgeCount_split (r := r) hS (Ne.symm hij) hjJ
  rw [insert_comm j i J, ← commonLinks_comm] at h2
  rw [h1, h2]
  push_cast
  ring

/-- Degree form: `deg i = deg j` forces `h_{ij} = h_{ji}`. -/
theorem hLink_symm_of_degree {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} (hij : i ≠ j)
    (hdeg : (S.filter (fun e => i ∈ e)).card = (S.filter (fun e => j ∈ e)).card) :
    hLink S r i j = hLink S r j i := by
  have h := edgeCount_sub_eq (r := r) (J := ∅) hS hij (not_mem_empty i) (not_mem_empty j)
  have hdeg' : ∀ v : α, edgeCount S (insert v ∅) = (S.filter (fun e => v ∈ e)).card := by
    intro v; simp [edgeCount]
  rw [hdeg' i, hdeg' j, hdeg] at h
  simp only [empty_subset, filter_True, sub_self] at h
  unfold hLink
  omega

/-- The exchange `iA, jB ↦ jA, iB` with `A ∈ 𝒟_i`, `B ∈ 𝒟_j` removes two members and
inserts two new nonmembers. -/
theorem exchange_valid {S : Finset (Finset α)} {r : ℕ} {i j : α} (hij : i ≠ j)
    {A B : Finset α} (hA : A ∈ exclusiveLinks S r i j) (hB : B ∈ exclusiveLinks S r j i) :
    insert i A ∈ S ∧ insert j B ∈ S ∧ insert j A ∉ S ∧ insert i B ∉ S ∧
      insert i A ≠ insert j B ∧ insert j A ≠ insert i B ∧ A ≠ B := by
  simp only [exclusiveLinks, mem_filter] at hA hB
  obtain ⟨hAr, hiA, hjA⟩ := hA
  obtain ⟨hBr, hjB, hiB⟩ := hB
  obtain ⟨-, hjA', -⟩ := mem_residuals.mp hAr
  obtain ⟨-, hiB', -⟩ := mem_residuals.mp hBr
  refine ⟨hiA, hjB, hjA, hiB, ?_, ?_, ?_⟩
  · intro h
    have : j ∈ insert i A := h ▸ mem_insert_self j B
    simp [hjA', Ne.symm hij] at this
  · intro h
    have : j ∈ insert i B := h ▸ mem_insert_self j A
    rcases mem_insert.mp this with h' | h'
    · exact hij h'.symm
    · exact (mem_residuals.mp hBr).1 h'
  · rintro rfl; exact hiB hiA

/-- Counting through a two-member replacement. -/
theorem swap_filter_card {β : Type*} [DecidableEq β] (H : Finset β) (e f a b : β)
    (P : β → Prop) [DecidablePred P] (he : e ∈ H) (hf : f ∈ H) (ha : a ∉ H) (hb : b ∉ H)
    (hef : e ≠ f) (hab : a ≠ b) :
    ((insert a (insert b ((H.erase e).erase f))).filter P).card +
        (if P e then 1 else 0) + (if P f then 1 else 0) =
      (H.filter P).card + (if P a then 1 else 0) + (if P b then 1 else 0) := by
  let g : β → ℕ := fun x => if P x then 1 else 0
  have hfa : a ∉ (H.erase e).erase f := by simp [ha]
  have hfb : b ∉ (H.erase e).erase f := by simp [hb]
  have hfab : a ∉ insert b ((H.erase e).erase f) := by simp [hab, hfa]
  have hfe : f ∈ H.erase e := by simp [hf, hef.symm]
  rw [card_filter, card_filter]
  rw [sum_insert hfab, sum_insert hfb]
  have h1 := sum_erase_add H he (f := g)
  have h2 := sum_erase_add (H.erase e) hfe (f := g)
  dsimp [g] at *
  omega

/-- Old minus new value of `Y_I` under the exchange, for `i ∈ I`. (If also `j ∈ I`,
both indicators vanish since `j ∉ A, B`.) -/
theorem exchange_change {S : Finset (Finset α)} {r : ℕ} {i j : α} (hij : i ≠ j)
    {A B : Finset α} (hA : A ∈ exclusiveLinks S r i j) (hB : B ∈ exclusiveLinks S r j i)
    {I : Finset α} (hiI : i ∈ I) :
    (edgeCount S I : ℤ) -
        edgeCount (swapFamily S (insert i A) (insert j B) (insert j A) (insert i B)) I =
      (if I.erase i ⊆ A then 1 else 0) - (if I.erase i ⊆ B then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := exchange_valid hij hA hB
  have hiA : i ∉ A := by
    simp only [exclusiveLinks, mem_filter] at hA; exact (mem_residuals.mp hA.1).1
  have hjB : j ∉ B := by
    simp only [exclusiveLinks, mem_filter] at hB; exact (mem_residuals.mp hB.1).1
  have hjA : j ∉ A := by
    simp only [exclusiveLinks, mem_filter] at hA; exact (mem_residuals.mp hA.1).2.1
  have hiB : i ∉ B := by
    simp only [exclusiveLinks, mem_filter] at hB; exact (mem_residuals.mp hB.1).2.1
  have key := swap_filter_card S (insert i A) (insert j B) (insert j A) (insert i B)
    (fun e => I ⊆ e) h1 h2 h3 h4 h5 h6
  have e1 : (I ⊆ insert i A) ↔ I.erase i ⊆ A := subset_insert_iff
  have e2 : ¬ (I ⊆ insert j B) := by
    intro h; have := h hiI; simp [hij, hiB] at this
  have e3 : ¬ (I ⊆ insert j A) := by
    intro h; have := h hiI; simp [hij, hiA] at this
  have e4 : (I ⊆ insert i B) ↔ I.erase i ⊆ B := subset_insert_iff
  dsimp only at key
  simp only [e1, e2, e3, e4, if_false] at key
  unfold edgeCount swapFamily
  split_ifs at key ⊢ <;> omega

/-- Exchanges with both or neither of `i, j` in `I` do not change `Y_I`. -/
theorem exchange_change_zero {S : Finset (Finset α)} {r : ℕ} {i j : α} (hij : i ≠ j)
    {A B : Finset α} (hA : A ∈ exclusiveLinks S r i j) (hB : B ∈ exclusiveLinks S r j i)
    {I : Finset α} (hI : (i ∈ I ↔ j ∈ I)) :
    edgeCount (swapFamily S (insert i A) (insert j B) (insert j A) (insert i B)) I =
      edgeCount S I := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := exchange_valid hij hA hB
  have hiA : i ∉ A := by
    simp only [exclusiveLinks, mem_filter] at hA; exact (mem_residuals.mp hA.1).1
  have hjB : j ∉ B := by
    simp only [exclusiveLinks, mem_filter] at hB; exact (mem_residuals.mp hB.1).1
  have hjA : j ∉ A := by
    simp only [exclusiveLinks, mem_filter] at hA; exact (mem_residuals.mp hA.1).2.1
  have hiB : i ∉ B := by
    simp only [exclusiveLinks, mem_filter] at hB; exact (mem_residuals.mp hB.1).2.1
  have key := swap_filter_card S (insert i A) (insert j B) (insert j A) (insert i B)
    (fun e => I ⊆ e) h1 h2 h3 h4 h5 h6
  have hA' : (I ⊆ insert i A) ↔ (I ⊆ insert j A) := by
    by_cases hi : i ∈ I
    · have hj := hI.mp hi
      constructor
      · intro h; have := h hj; simp [Ne.symm hij, hjA] at this
      · intro h; have := h hi; simp [hij, hiA] at this
    · have hj : j ∉ I := fun h => hi (hI.mpr h)
      rw [subset_insert_iff_of_not_mem hi, subset_insert_iff_of_not_mem hj]
  have hB' : (I ⊆ insert j B) ↔ (I ⊆ insert i B) := by
    by_cases hi : i ∈ I
    · have hj := hI.mp hi
      constructor
      · intro h; have := h hi; simp [hij, hiB] at this
      · intro h; have := h hj; simp [Ne.symm hij, hjB] at this
    · have hj : j ∉ I := fun h => hi (hI.mpr h)
      rw [subset_insert_iff_of_not_mem hi, subset_insert_iff_of_not_mem hj]
  dsimp only at key
  simp only [hA', hB'] at key
  unfold edgeCount swapFamily
  omega

omit [Fintype α] [DecidableEq α] in
/-- Abstract double sum: `∑_{A,B} (f A - f B) = #𝒟_j ∑ f - #𝒟_i ∑ f`. -/
theorem double_sum_sub {R : Type*} [CommRing R] (s t : Finset (Finset α))
    (f : Finset α → R) :
    ∑ A ∈ s, ∑ B ∈ t, (f A - f B) =
      (t.card : R) * ∑ A ∈ s, f A - (s.card : R) * ∑ B ∈ t, f B := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]

/-- The paper's first displayed identity, with `J = I - i`, under `h_{ij} = h_{ji}`. -/
theorem exclusive_double_sum {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} {J : Finset α}
    (hij : i ≠ j) (hiJ : i ∉ J) (hjJ : j ∉ J) (hsym : hLink S r i j = hLink S r j i) :
    ∑ A ∈ exclusiveLinks S r i j, ∑ B ∈ exclusiveLinks S r j i,
        ((if J ⊆ A then 1 else 0 : ℤ) - (if J ⊆ B then 1 else 0)) =
      (hLink S r i j : ℤ) * ((edgeCount S (insert i J) : ℤ) - edgeCount S (insert j J)) := by
  rw [double_sum_sub, edgeCount_sub_eq hS hij hiJ hjJ]
  unfold hLink at hsym ⊢
  rw [← hsym]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Sum of the exchange changes of `Y_I` over `𝒟_i × 𝒟_j`, for `i ∈ I`, `j ∉ I`. -/
theorem exchange_sum {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) {i j : α} (hij : i ≠ j)
    (hsym : hLink S r i j = hLink S r j i) {I : Finset α} (hiI : i ∈ I) (hjI : j ∉ I) :
    ∑ A ∈ exclusiveLinks S r i j, ∑ B ∈ exclusiveLinks S r j i,
        ((edgeCount S I : ℤ) -
          edgeCount (swapFamily S (insert i A) (insert j B) (insert j A) (insert i B)) I) =
      (hLink S r i j : ℤ) *
        ((edgeCount S I : ℤ) - edgeCount S (insert j (I.erase i))) := by
  have hJ : insert i (I.erase i) = I := insert_erase hiI
  have hiJ : i ∉ I.erase i := not_mem_erase i I
  have hjJ : j ∉ I.erase i := fun h => hjI (mem_of_mem_erase h)
  rw [sum_congr rfl (fun A hA => sum_congr rfl (fun B hB => exchange_change hij hA hB hiI))]
  rw [exclusive_double_sum hS hij hiJ hjJ hsym, hJ]

/-- `h_{ij} ≤ deg i`. -/
theorem hLink_le_degree (S : Finset (Finset α)) (r : ℕ) (i j : α) :
    hLink S r i j ≤ (S.filter (fun e => i ∈ e)).card := by
  unfold hLink
  refine card_le_card_of_injOn (fun A => insert i A) ?_ ?_
  · intro A hA
    simp only [exclusiveLinks, mem_filter] at hA ⊢
    exact ⟨hA.2.1, mem_insert_self i A⟩
  · intro A hA B hB hAB
    simp only [exclusiveLinks, mem_coe, mem_filter] at hA hB
    have := congrArg (fun e => e.erase i) hAB
    simpa [erase_insert (mem_residuals.mp hA.1).1, erase_insert (mem_residuals.mp hB.1).1]
      using this

/-- `h_{ji} ≤ #(r-sets through i) - deg i`; with `h_{ij} = h_{ji}` this gives
`h_{ij} ≤ D - d`. -/
theorem hLink_le_codegree {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (i j : α) :
    hLink S r j i + (S.filter (fun e => i ∈ e)).card ≤
      Nat.choose (Fintype.card α - 1) (r - 1) := by
  let T : Finset (Finset α) := (powersetCard (r - 1) (univ.erase i)).image (fun A => insert i A)
  have hinj : Set.InjOn (fun A => insert i A)
      (((powersetCard (r - 1) (univ.erase i) : Finset (Finset α))) : Set (Finset α)) := by
    intro A hA B hB hAB
    rw [mem_coe, mem_powersetCard] at hA hB
    have hiA : i ∉ A := fun h => by simpa using hA.1 h
    have hiB : i ∉ B := fun h => by simpa using hB.1 h
    have := congrArg (fun e => e.erase i) hAB
    simpa [erase_insert hiA, erase_insert hiB] using this
  have hT : T.card = Nat.choose (Fintype.card α - 1) (r - 1) := by
    rw [card_image_of_injOn hinj, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ]
  have hsub : S.filter (fun e => i ∈ e) ⊆ T := by
    intro e he
    simp only [mem_filter] at he
    simp only [T, mem_image, mem_powersetCard]
    refine ⟨e.erase i, ⟨fun x hx => by simp [ne_of_mem_erase hx], ?_⟩, insert_erase he.2⟩
    rw [card_erase_of_mem he.2, hS e he.1]
  have hle : hLink S r j i ≤ (T \ S.filter (fun e => i ∈ e)).card := by
    unfold hLink
    refine card_le_card_of_injOn (fun A => insert i A) ?_ ?_
    · intro A hA
      simp only [exclusiveLinks, mem_filter] at hA
      obtain ⟨hres, -, hiA⟩ := hA
      rw [residuals_comm] at hres
      obtain ⟨hiA', -, hc⟩ := mem_residuals.mp hres
      simp only [mem_sdiff, mem_filter, not_and]
      refine ⟨?_, fun h => absurd h hiA⟩
      simp only [T, mem_image, mem_powersetCard]
      refine ⟨A, ⟨fun x hx => ?_, hc⟩, rfl⟩
      simp only [mem_erase, mem_univ, and_true]
      rintro rfl; exact hiA' hx
    · intro A hA B hB hAB
      simp only [exclusiveLinks, mem_coe, mem_filter] at hA hB
      rw [residuals_comm] at hA hB
      have := congrArg (fun e => e.erase i) hAB
      simpa [erase_insert (mem_residuals.mp hA.1).1, erase_insert (mem_residuals.mp hB.1).1]
        using this
  rw [card_sdiff hsub, hT] at hle
  have := card_le_card hsub
  omega

end Family

section StateSpec
variable {n r d : ℕ}

/-- The edges of a state as a family of vertex sets. -/
def edgeSets (h : State n r d) : Finset (Finset (Fin n)) :=
  h.val.map (Function.Embedding.subtype _)

theorem edgeSets_card (h : State n r d) : ∀ e ∈ edgeSets h, e.card = r := by
  intro e he
  simp only [edgeSets, mem_map, Function.Embedding.coe_subtype] at he
  obtain ⟨x, -, rfl⟩ := he
  exact x.property

theorem edgeSets_degree (h : State n r d) (v : Fin n) :
    ((edgeSets h).filter (fun e => v ∈ e)).card = d := by
  rw [edgeSets, filter_map, card_map]
  exact h.property v

/-- Regularity gives `h_{ij} = h_{ji}` (`main.tex`, Section 3). -/
theorem state_hLink_symm (h : State n r d) {i j : Fin n} (hij : i ≠ j) :
    hLink (edgeSets h) r i j = hLink (edgeSets h) r j i :=
  hLink_symm_of_degree (edgeSets_card h) hij
    ((edgeSets_degree h i).trans (edgeSets_degree h j).symm)

/-- `h_{ij} ≤ min(d, D - d)`, so `0 ≤ w_{ij} ≤ 1` with `q = min(d, D - d)`. -/
theorem state_hLink_le (h : State n r d) (i j : Fin n) :
    hLink (edgeSets h) r i j ≤ min d (Nat.choose (n - 1) (r - 1) - d) := by
  have h1 := hLink_le_degree (edgeSets h) r i j
  have h2 := hLink_le_codegree (edgeSets_card h) j i
  rw [edgeSets_degree] at h1 h2
  rw [Fintype.card_fin] at h2
  omega

/-- The paper's identity `∑_{A ∈ 𝒟_i, B ∈ 𝒟_j} (1_{I-i ⊆ A} - 1_{I-i ⊆ B}) = h_{ij}(Y_I - Y_{I-i+j})`
for a state, `i ∈ I`, `j ∉ I`. -/
theorem state_exclusive_double_sum (h : State n r d) {i j : Fin n} (hij : i ≠ j)
    {I : Finset (Fin n)} (hiI : i ∈ I) (hjI : j ∉ I) :
    ∑ A ∈ exclusiveLinks (edgeSets h) r i j, ∑ B ∈ exclusiveLinks (edgeSets h) r j i,
        ((if I.erase i ⊆ A then 1 else 0 : ℤ) - (if I.erase i ⊆ B then 1 else 0)) =
      (hLink (edgeSets h) r i j : ℤ) *
        ((edgeCount (edgeSets h) I : ℤ) - edgeCount (edgeSets h) (insert j (I.erase i))) := by
  rw [exclusive_double_sum (edgeSets_card h) hij (not_mem_erase i I)
    (fun hj => hjI (mem_of_mem_erase hj)) (state_hLink_symm h hij), insert_erase hiI]

/-- Sum over `𝒟_i × 𝒟_j` of the old-minus-new change of `Y_I` under the exchanges
`iA, jB ↦ jA, iB`, for a state, `i ∈ I`, `j ∉ I`. -/
theorem state_exchange_sum (h : State n r d) {i j : Fin n} (hij : i ≠ j)
    {I : Finset (Fin n)} (hiI : i ∈ I) (hjI : j ∉ I) :
    ∑ A ∈ exclusiveLinks (edgeSets h) r i j, ∑ B ∈ exclusiveLinks (edgeSets h) r j i,
        ((edgeCount (edgeSets h) I : ℤ) -
          edgeCount (swapFamily (edgeSets h) (insert i A) (insert j B)
            (insert j A) (insert i B)) I) =
      (hLink (edgeSets h) r i j : ℤ) *
        ((edgeCount (edgeSets h) I : ℤ) - edgeCount (edgeSets h) (insert j (I.erase i))) :=
  exchange_sum (edgeSets_card h) hij (state_hLink_symm h hij) hiI hjI

end StateSpec

end P17S1
end RHM
