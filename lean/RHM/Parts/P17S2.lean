import RHM.Parts.P17S1

/-!
# RHM-17-2: coordinate averages of the codegree observables

`main.tex`, Section "Codegrees and rooted patterns" (L205-240 at 7f61b43).
For a family of `r`-sets and `ℓ - 1` distinct vertices `J`,
`∑_{j ∉ J} Y_{J+j} = (r - ℓ + 1) Y_J`, by double counting the pairs
(member containing `J`, vertex of that member outside `J`).
With `C_ℓ(x) = (r - ℓ)! Y_{x} / n^{r-ℓ}` on injective `ℓ`-tuples and `0` on
tuples with a repetition, this gives `E_j C_ℓ((I-i)+j) = C_{ℓ-1}(I-i)` for
`ℓ ≥ 2`, where `E_j` is the uniform average over all `n` vertices
(with repetition) and the new vertex is placed at any coordinate.

`Y` is `RHM.P17S1.edgeCount`. Only the cardinality condition on members is used;
regularity is not needed.
-/
namespace RHM
namespace P17S2

open Finset RHM.P17S1

section Family
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Double count: `∑_{j ∉ J} Y_{J+j} = (r - |J|) Y_J` for a family of `r`-sets. -/
theorem sum_edgeCount_insert {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (J : Finset α) :
    ∑ j ∈ univ \ J, edgeCount S (insert j J) = (r - J.card) * edgeCount S J := by
  set T := S.filter (fun e => J ⊆ e) with hT
  have step : ∀ j ∈ univ \ J, edgeCount S (insert j J) = (T.filter (fun e => j ∈ e)).card := by
    intro j _
    unfold edgeCount
    rw [hT, filter_filter]
    congr 1
    apply filter_congr
    intro e _
    rw [insert_subset_iff]
    tauto
  rw [sum_congr rfl step]
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have inner : ∀ e ∈ T, (∑ j ∈ univ \ J, if j ∈ e then 1 else 0) = r - J.card := by
    intro e he
    rw [hT, mem_filter] at he
    rw [← sum_filter, ← card_eq_sum_ones]
    have : (univ \ J).filter (fun j => j ∈ e) = e \ J := by
      ext x; simp [and_comm]
    rw [this, card_sdiff he.2, hS e he.1]
  rw [sum_congr rfl inner, sum_const, smul_eq_mul, mul_comm, edgeCount, ← hT]
  rw [card_eq_sum_ones]

/-- The same count with the excluded vertices removed by an indicator. -/
theorem sum_edgeCount_insert_ite {S : Finset (Finset α)} {r : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (J : Finset α) :
    ∑ j, (if j ∈ J then 0 else edgeCount S (insert j J)) = (r - J.card) * edgeCount S J := by
  rw [← sum_edgeCount_insert hS J, sum_ite, sum_const_zero, zero_add]
  congr 1
  ext j; simp

/-- `C_m(x)`: `(r - m)! Y_{x} / n^{r-m}` on injective tuples, `0` on repetitions.
Here `n = Fintype.card α`. -/
noncomputable def codeg (S : Finset (Finset α)) (r m : ℕ) (x : Fin m → α) : ℝ :=
  if Function.Injective x then
    (Nat.factorial (r - m) : ℝ) * edgeCount S (univ.image x) /
      (Fintype.card α : ℝ) ^ (r - m)
  else 0

omit [Fintype α] [DecidableEq α] in
theorem insertNth_injective_iff {m : ℕ} (p : Fin (m + 1)) (j : α) (x : Fin m → α) :
    Function.Injective (Fin.insertNth p j x) ↔ j ∉ Set.range x ∧ Function.Injective x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have := h (a₁ := p) (a₂ := p.succAbove k) (by
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hk])
      exact Fin.succAbove_ne p k this.symm
    · intro a b hab
      apply Fin.succAbove_right_injective (p := p)
      apply h
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, hab]
  · rintro ⟨hj, hx⟩ a b hab
    induction a using Fin.succAboveCases p with
    | x =>
      induction b using Fin.succAboveCases p with
      | x => rfl
      | p b =>
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact (hj ⟨b, hab.symm⟩).elim
    | p a =>
      induction b using Fin.succAboveCases p with
      | x =>
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
        exact (hj ⟨a, hab⟩).elim
      | p b =>
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
        rw [hx hab]

omit [Fintype α] in
theorem image_insertNth {m : ℕ} (p : Fin (m + 1)) (j : α) (x : Fin m → α) :
    univ.image (Fin.insertNth p j x) = insert j (univ.image x) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert]
  rw [Fin.exists_iff_succAbove p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro (h | ⟨k, hk⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨k, hk⟩
  · rintro (h | ⟨k, hk⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨k, hk⟩

/-- `∑_j C_{m+1}(x with j inserted at p) = (r - m)! Y_x / n^{r-m-1}` for injective `x`. -/
theorem sum_codeg_insertNth {S : Finset (Finset α)} {r m : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (p : Fin (m + 1)) (x : Fin m → α) :
    ∑ j, codeg S r (m + 1) (Fin.insertNth p j x) =
      if Function.Injective x then
        (Nat.factorial (r - (m + 1)) : ℝ) * ((r - m : ℕ) : ℝ) * edgeCount S (univ.image x) /
          (Fintype.card α : ℝ) ^ (r - (m + 1))
      else 0 := by
  by_cases hx : Function.Injective x
  · rw [if_pos hx]
    have hJ : (univ.image x).card = m := by
      rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]
    have term : ∀ j, codeg S r (m + 1) (Fin.insertNth p j x) =
        (Nat.factorial (r - (m + 1)) : ℝ) / (Fintype.card α : ℝ) ^ (r - (m + 1)) *
          ((if j ∈ univ.image x then 0 else edgeCount S (insert j (univ.image x)) : ℕ) : ℝ) := by
      intro j
      unfold codeg
      by_cases hj : j ∈ univ.image x
      · have hr : j ∈ Set.range x := by simpa using hj
        rw [if_neg (fun h => ((insertNth_injective_iff p j x).1 h).1 hr), if_pos hj]
        simp
      · have hr : j ∉ Set.range x := by simpa using hj
        rw [if_pos ((insertNth_injective_iff p j x).2 ⟨hr, hx⟩), if_neg hj, image_insertNth]
        ring
    rw [sum_congr rfl (fun j _ => term j), ← mul_sum, ← Nat.cast_sum,
      sum_edgeCount_insert_ite hS, hJ]
    push_cast
    ring
  · rw [if_neg hx]
    apply sum_eq_zero
    intro j _
    unfold codeg
    rw [if_neg (fun h => hx ((insertNth_injective_iff p j x).1 h).2)]

/-- Coordinate average (`main.tex`, `E_j C_ℓ((I-i)+j) = C_{ℓ-1}(I-i)`, `ℓ = m + 1 ≥ 2`):
the uniform average over the inserted vertex, at any coordinate `p`, of `C_{m+1}`
is `C_m`. The hypothesis `m + 1 ≤ r` is `ℓ ≤ r`; `m ≥ 1` is not needed. -/
theorem codeg_marginal {S : Finset (Finset α)} {r m : ℕ}
    (hS : ∀ e ∈ S, e.card = r) (hm : m + 1 ≤ r) (hn : 0 < Fintype.card α)
    (p : Fin (m + 1)) (x : Fin m → α) :
    (∑ j, codeg S r (m + 1) (Fin.insertNth p j x)) / (Fintype.card α : ℝ) =
      codeg S r m x := by
  rw [sum_codeg_insertNth hS p x]
  unfold codeg
  by_cases hx : Function.Injective x
  · rw [if_pos hx, if_pos hx]
    have hn' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨t, ht⟩ : ∃ t, r - m = t + 1 := ⟨r - (m + 1), by omega⟩
    have ht' : r - (m + 1) = t := by omega
    rw [ht, ht', Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring_nf
    simp
  · rw [if_neg hx, if_neg hx, zero_div]

end Family

section StateVersion
variable {n r d : ℕ}

/-- `∑_{j ∉ J} Y_{J+j} = (r - |J|) Y_J` for the edges of a state. -/
theorem state_sum_edgeCount_insert (h : State n r d) (J : Finset (Fin n)) :
    ∑ j ∈ univ \ J, edgeCount (edgeSets h) (insert j J) = (r - J.card) * edgeCount (edgeSets h) J :=
  sum_edgeCount_insert (edgeSets_card h) J

/-- `E_j C_ℓ((I-i)+j) = C_{ℓ-1}(I-i)` for a state, with `ℓ = m + 1 ≤ r`, `n > 0`. -/
theorem state_codeg_marginal (h : State n r d) {m : ℕ} (hm : m + 1 ≤ r) (hn : 0 < n)
    (p : Fin (m + 1)) (x : Fin m → Fin n) :
    (∑ j, codeg (edgeSets h) r (m + 1) (Fin.insertNth p j x)) / (n : ℝ) =
      codeg (edgeSets h) r m x := by
  have := codeg_marginal (edgeSets_card h) hm (by simpa using hn) p x
  simpa using this

end StateVersion

end P17S2
end RHM
