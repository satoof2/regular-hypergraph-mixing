import RHM.Basic
import RHM.Parts.P17S1
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# RHM-20-1: correlation and common links

`main.tex`, Section "Correlations of links" (L282-291 at 7f61b43). For `i ≠ j`
the paper states the exact identities
`B_{ij} + p² = (r-1)!/n^{r-1} · (q - Y_{ij} - h_{ij})` and
`w_{ij} = 1 - p - B_{ij}/p - Y_{ij}/q`.

Conventions (as in the paper):
* `X(i,a)` for `a : Fin (r-1) → α` is `1` if the `r` vertices `i, a₁, …, a_{r-1}` are
  distinct and form a member of `S`, and `0` otherwise (`linkInd`).
* `Z = X - p` everywhere, also on repetitions; `B_{ij} = 𝔼_a Z(i,a) Z(j,a)` with the
  uniform average over all `n^{r-1}` tuples (`corrB`, using `RHM.mean`).
* `Y_{ij} = edgeCount S {i, j}`, `h_{ij} = hLink S r i j`, `w_{ij} = h_{ij}/q`
  (from `RHM.P17S1`).

Everything is proved for a finite family `S` of `r`-sets in which `i` and `j` have
degree `q`; the specialization to `RHM.State` is at the end. Nothing about the
chain is used.
-/
namespace RHM
namespace P20S1

open Finset P17S1

section Counting
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- An `m`-tuple whose image is a given `m`-set is injective. -/
theorem injective_of_image_eq {m : ℕ} {a : Fin m → α} {A : Finset α}
    (hA : A.card = m) (ha : univ.image a = A) : Function.Injective a := by
  have h : (univ.image a).card = (univ : Finset (Fin m)).card := by
    rw [ha, hA, card_univ, Fintype.card_fin]
  have := card_image_iff.mp h
  rw [coe_univ] at this
  exact Set.injective_iff_injOn_univ.mpr this

/-- Each `m`-set is the image of exactly `m!` tuples `Fin m → α`. -/
theorem card_tuples_image_eq {m : ℕ} {A : Finset α} (hA : A.card = m) :
    (univ.filter (fun a : Fin m → α => univ.image a = A)).card = m.factorial := by
  have ht : (univ : Finset (Fin m ↪ A)).card = m.factorial := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hA, Fintype.card_fin,
      Nat.descFactorial_self]
  rw [← ht]
  refine card_bij'
    (fun a ha => ⟨fun k => ⟨a k, by
        have ha' := (mem_filter.mp ha).2
        rw [← ha']; exact mem_image_of_mem a (mem_univ k)⟩, by
        intro k l hkl
        have ha' := (mem_filter.mp ha).2
        exact injective_of_image_eq hA ha' (congrArg Subtype.val hkl)⟩)
    (fun e _ => fun k => (e k : α)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro e _
    simp only [mem_filter, mem_univ, true_and]
    have hinj : Function.Injective (fun k => (e k : α)) :=
      fun k l hkl => e.injective (Subtype.ext hkl)
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨k, -, rfl⟩ := mem_image.mp hx
      exact (e k).property
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hA]
  · intro a _; rfl
  · intro e _; rfl

/-- Counting injective tuples by their image: for any property `P` of sets,
`#{a injective, P(im a)} = m! · #{A : |A| = m, P A}`. -/
theorem card_injective_tuples (m : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    (univ.filter (fun a : Fin m → α => Function.Injective a ∧ P (univ.image a))).card =
      m.factorial * ((powersetCard m univ).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := fun a : Fin m → α => univ.image a)
    (t := (powersetCard m univ).filter P)]
  · rw [sum_congr rfl (g := fun _ => m.factorial), sum_const, smul_eq_mul, mul_comm]
    intro A hA
    obtain ⟨hAm, -⟩ := mem_filter.mp hA
    have hAc : A.card = m := (mem_powersetCard.mp hAm).2
    rw [← card_tuples_image_eq hAc, filter_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      exact ⟨⟨injective_of_image_eq hAc h, h ▸ (mem_filter.mp hA).2⟩, h⟩
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq]
    refine ⟨⟨subset_univ _, ?_⟩, ha.2⟩
    rw [card_image_of_injective _ ha.1, card_univ, Fintype.card_fin]

/-- Residual sets of `i` in an `r`-uniform family are in bijection with the members through
`i`. -/
theorem card_link_eq_degree {S : Finset (Finset α)} {r : ℕ} (hS : ∀ e ∈ S, e.card = r)
    (i : α) :
    ((powersetCard (r - 1) univ).filter (fun A => i ∉ A ∧ insert i A ∈ S)).card =
      (S.filter (fun e => i ∈ e)).card := by
  refine card_nbij' (fun A => insert i A) (fun e => e.erase i) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter] at hA ⊢
    exact ⟨hA.2.2, mem_insert_self i A⟩
  · intro e he
    simp only [mem_coe, mem_filter, mem_powersetCard] at he ⊢
    refine ⟨⟨subset_univ _, ?_⟩, not_mem_erase i e, ?_⟩
    · rw [card_erase_of_mem he.2, hS e he.1]
    · rw [insert_erase he.2]; exact he.1
  · intro A hA
    simp only [mem_coe, mem_filter] at hA
    exact erase_insert hA.2.1
  · intro e he
    simp only [mem_coe, mem_filter] at he
    exact insert_erase he.2

/-- The filter description of `commonLinks` over all `(r-1)`-sets. -/
theorem commonLinks_eq_filter (S : Finset (Finset α)) (r : ℕ) (i j : α) :
    commonLinks S r i j = (powersetCard (r - 1) univ).filter
      (fun A => (i ∉ A ∧ insert i A ∈ S) ∧ (j ∉ A ∧ insert j A ∈ S)) := by
  ext A
  simp only [commonLinks, mem_filter, mem_residuals, mem_powersetCard, subset_univ, true_and]
  tauto

/-- Regularity at `i`: `#common + Y_{ij} + h_{ij} = deg i`. This is the count
"common residual sets = q - Y_{ij} - h_{ij}". -/
theorem card_commonLinks_add {S : Finset (Finset α)} {r : ℕ} (hS : ∀ e ∈ S, e.card = r)
    {i j : α} (hij : i ≠ j) :
    (commonLinks S r i j).card + edgeCount S {i, j} + hLink S r i j =
      (S.filter (fun e => i ∈ e)).card := by
  have h := edgeCount_split (r := r) (J := ∅) hS hij (not_mem_empty i)
  have h1 : edgeCount S (insert i ∅) = (S.filter (fun e => i ∈ e)).card := by
    simp [edgeCount]
  have h2 : edgeCount S (insert i (insert j ∅)) = edgeCount S {i, j} := by
    simp
  simp only [empty_subset, filter_True] at h
  rw [h1, h2] at h
  unfold hLink
  omega

end Counting

section Correlation
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The paper's `X(i,a)`: `1` iff `i, a₁, …, a_m` are distinct and form a member of `S`. -/
def linkInd (S : Finset (Finset α)) {m : ℕ} (i : α) (a : Fin m → α) : ℝ :=
  if Function.Injective a ∧ (i ∉ univ.image a ∧ insert i (univ.image a) ∈ S) then 1 else 0

/-- The paper's `B_{ij} = 𝔼_a (X(i,a) - p)(X(j,a) - p)` over all `n^{r-1}` tuples. -/
noncomputable def corrB (S : Finset (Finset α)) (r : ℕ) (p : ℝ) (i j : α) : ℝ :=
  mean (Ω := Fin (r - 1) → α) (fun a => (linkInd S i a - p) * (linkInd S j a - p))

omit [DecidableEq α] in
theorem card_tuples (m : ℕ) : (Fintype.card (Fin m → α) : ℝ) = (Fintype.card α : ℝ) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring

omit [Fintype α] in
theorem linkInd_mul (S : Finset (Finset α)) {m : ℕ} (i j : α) (a : Fin m → α) :
    linkInd S i a * linkInd S j a =
      if Function.Injective a ∧ ((i ∉ univ.image a ∧ insert i (univ.image a) ∈ S) ∧
        (j ∉ univ.image a ∧ insert j (univ.image a) ∈ S)) then 1 else 0 := by
  unfold linkInd
  split_ifs <;> simp_all

/-- `𝔼_a X(i,a) = (r-1)! · deg i / n^{r-1}`; equal to `p` under regularity. -/
theorem mean_linkInd {S : Finset (Finset α)} {r : ℕ} (hS : ∀ e ∈ S, e.card = r)
    (i : α) :
    mean (Ω := Fin (r - 1) → α) (linkInd S i) =
      ((r - 1).factorial * (S.filter (fun e => i ∈ e)).card : ℝ) /
        (Fintype.card α : ℝ) ^ (r - 1) := by
  unfold mean linkInd
  rw [sum_boole, card_tuples, card_injective_tuples (r - 1)
    (fun A => i ∉ A ∧ insert i A ∈ S), card_link_eq_degree hS i]
  push_cast; ring

/-- `𝔼_a X(i,a) X(j,a) = (r-1)! · #common / n^{r-1}`. -/
theorem mean_linkInd_mul (S : Finset (Finset α)) (r : ℕ) (i j : α) :
    mean (Ω := Fin (r - 1) → α) (fun a => linkInd S i a * linkInd S j a) =
      ((r - 1).factorial * (commonLinks S r i j).card : ℝ) /
        (Fintype.card α : ℝ) ^ (r - 1) := by
  unfold mean
  simp_rw [linkInd_mul]
  rw [sum_boole, card_tuples, card_injective_tuples (r - 1)
    (fun A => (i ∉ A ∧ insert i A ∈ S) ∧ (j ∉ A ∧ insert j A ∈ S)),
    ← commonLinks_eq_filter]
  push_cast; ring

/-- Centering a product on a finite type: `𝔼(f-c)(g-c) = 𝔼fg - c𝔼f - c𝔼g + c²`. -/
theorem mean_centered_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) (c : ℝ) :
    mean (fun x => (f x - c) * (g x - c)) =
      mean (fun x => f x * g x) - c * mean f - c * mean g + c ^ 2 := by
  unfold mean
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∑ x, (f x - c) * (g x - c) =
      ∑ x, f x * g x - c * ∑ x, f x - c * ∑ x, g x + Fintype.card Ω * c ^ 2 := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_add_distrib, mul_sum, sum_const,
      card_univ, nsmul_eq_mul]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    simp only [sum_sub_distrib, ← mul_sum]
    ring_nf
    simp only [mul_sum, sum_mul]
    ring_nf
  rw [this]; field_simp; ring

/-- **First identity (main.tex L289).** If `i ≠ j` both have degree `q` and
`p = (r-1)! q / n^{r-1}`, then `B_{ij} + p² = (r-1)!/n^{r-1} · (q - Y_{ij} - h_{ij})`. -/
theorem corrB_add_sq {S : Finset (Finset α)} {r q : ℕ} (hS : ∀ e ∈ S, e.card = r)
    {i j : α} (hij : i ≠ j)
    (hi : (S.filter (fun e => i ∈ e)).card = q) (hj : (S.filter (fun e => j ∈ e)).card = q) :
    corrB S r ((r - 1).factorial * q / (Fintype.card α : ℝ) ^ (r - 1)) i j +
        ((r - 1).factorial * q / (Fintype.card α : ℝ) ^ (r - 1)) ^ 2 =
      (r - 1).factorial / (Fintype.card α : ℝ) ^ (r - 1) *
        ((q : ℝ) - edgeCount S {i, j} - hLink S r i j) := by
  haveI : Nonempty α := ⟨i⟩
  unfold corrB
  rw [mean_centered_mul, mean_linkInd_mul, mean_linkInd hS, mean_linkInd hS, hi, hj]
  have hc := card_commonLinks_add (r := r) hS hij
  rw [hi] at hc
  have hc' : ((commonLinks S r i j).card : ℝ) = q - edgeCount S {i, j} - hLink S r i j := by
    rw [← hc]; push_cast; ring
  rw [hc']
  ring

/-- **Second identity (main.tex L290), `common_link_weight_identity`.** With `q > 0`,
`w_{ij} = h_{ij}/q = 1 - p - B_{ij}/p - Y_{ij}/q` for `i ≠ j`. -/
theorem common_link_weight_identity {S : Finset (Finset α)} {r q : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (hq : 0 < q) {i j : α} (hij : i ≠ j)
    (hi : (S.filter (fun e => i ∈ e)).card = q) (hj : (S.filter (fun e => j ∈ e)).card = q) :
    let p : ℝ := (r - 1).factorial * q / (Fintype.card α : ℝ) ^ (r - 1)
    (hLink S r i j : ℝ) / q = 1 - p - corrB S r p i j / p - (edgeCount S {i, j} : ℝ) / q := by
  intro p
  have hB := corrB_add_sq hS hij hi hj
  have hn : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp : 0 < p := by positivity
  have hB' : corrB S r p i j = p * (1 - edgeCount S {i, j} / q - hLink S r i j / q) - p ^ 2 := by
    have : corrB S r p i j = (r - 1).factorial / (Fintype.card α : ℝ) ^ (r - 1) *
        ((q : ℝ) - edgeCount S {i, j} - hLink S r i j) - p ^ 2 := by
      rw [← hB]; ring
    rw [this]; simp only [p]; field_simp; ring
  rw [hB']
  field_simp
  ring

end Correlation

section StateSpec
variable {n r q : ℕ}

/-- `B_{ij} + p² = (r-1)!/n^{r-1}(q - Y_{ij} - h_{ij})` on a `q`-regular state, `i ≠ j`. -/
theorem state_corrB_add_sq (h : State n r q) {i j : Fin n} (hij : i ≠ j) :
    corrB (edgeSets h) r ((r - 1).factorial * q / (n : ℝ) ^ (r - 1)) i j +
        ((r - 1).factorial * q / (n : ℝ) ^ (r - 1)) ^ 2 =
      (r - 1).factorial / (n : ℝ) ^ (r - 1) *
        ((q : ℝ) - edgeCount (edgeSets h) {i, j} - hLink (edgeSets h) r i j) := by
  have := corrB_add_sq (edgeSets_card h) hij (edgeSets_degree h i) (edgeSets_degree h j)
  simpa only [Fintype.card_fin] using this

/-- `w_{ij} = 1 - p - B_{ij}/p - Y_{ij}/q` on a `q`-regular state, `q > 0`, `i ≠ j`. -/
theorem state_common_link_weight_identity (h : State n r q) (hq : 0 < q)
    {i j : Fin n} (hij : i ≠ j) :
    let p : ℝ := (r - 1).factorial * q / (n : ℝ) ^ (r - 1)
    (hLink (edgeSets h) r i j : ℝ) / q =
      1 - p - corrB (edgeSets h) r p i j / p - (edgeCount (edgeSets h) {i, j} : ℝ) / q := by
  have := common_link_weight_identity (edgeSets_card h) hq hij
    (edgeSets_degree h i) (edgeSets_degree h j)
  simpa only [Fintype.card_fin] using this

/-- The same identity with `p = Parameters.p` for parameters whose `q` is the state degree. -/
theorem params_common_link_weight_identity (s : Parameters) (h : State s.n s.r s.q)
    (hq : 0 < s.q) {i j : Fin s.n} (hij : i ≠ j) :
    (hLink (edgeSets h) s.r i j : ℝ) / s.q =
      1 - s.p - corrB (edgeSets h) s.r s.p i j / s.p -
        (edgeCount (edgeSets h) {i, j} : ℝ) / s.q :=
  state_common_link_weight_identity h hq hij

end StateSpec

end P20S1
end RHM
