import RHM.Parts.P17S2

/-! Endpoint identities for the codegrees of RHM-17-2. -/
namespace RHM
namespace CodegreeEndpoints

open Finset P17S1 P17S2

variable {n r d : ℕ}

/-- A singleton codegree is the normalized degree at that vertex. -/
theorem codeg_one (h : State n r d) (i : Fin n) :
    codeg (edgeSets h) r 1 (fun _ => i) =
      (Nat.factorial (r - 1) : ℝ) * d / (n : ℝ) ^ (r - 1) := by
  have hinj : Function.Injective (fun _ : Fin 1 => i) := by
    intro a b _
    exact Subsingleton.elim a b
  have himage : univ.image (fun _ : Fin 1 => i) = {i} := by simp
  have hcount : edgeCount (edgeSets h) {i} = d := by
    simpa [edgeCount] using edgeSets_degree h i
  simp [codeg, hinj, himage, hcount]

/-- On the smaller-degree side (`d = q`), the first codegree is `Parameters.p`. -/
theorem codeg_one_eq_p (s : Parameters) (h : State s.n s.r s.d)
    (hsmall : s.d = s.q) (i : Fin s.n) :
    codeg (edgeSets h) s.r 1 (fun _ => i) = s.p := by
  rw [codeg_one, hsmall]
  rfl

/-- An injective `r`-tuple has an image of size `r`. -/
theorem image_card (x : Fin r → Fin n) (hx : Function.Injective x) :
    (univ.image x).card = r := by
  simpa using card_image_of_injective univ hx

/-- An `r`-edge containing the image of an injective `r`-tuple equals that image. -/
theorem containing_image_eq (h : State n r d) (x : Fin r → Fin n)
    (hx : Function.Injective x) {e : Finset (Fin n)} (he : e ∈ edgeSets h)
    (hsub : univ.image x ⊆ e) : e = univ.image x := by
  exact (eq_of_subset_of_card_le hsub (by rw [edgeSets_card h e he, image_card x hx])).symm

/-- The count at the full uniformity is exactly the indicator of the tuple's image. -/
theorem edgeCount_full (h : State n r d) (x : Fin r → Fin n)
    (hx : Function.Injective x) :
    edgeCount (edgeSets h) (univ.image x) =
      if univ.image x ∈ edgeSets h then 1 else 0 := by
  unfold edgeCount
  have hf : (edgeSets h).filter (fun e => univ.image x ⊆ e) =
      (edgeSets h).filter (fun e => e = univ.image x) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, hs⟩
      exact ⟨he, containing_image_eq h x hx he hs⟩
    · rintro ⟨he, rfl⟩
      exact ⟨he, Subset.rfl⟩
  rw [hf]
  have hsingleton : (edgeSets h).filter (fun e => e = univ.image x) =
      if univ.image x ∈ edgeSets h then {univ.image x} else ∅ := by
    by_cases he : univ.image x ∈ edgeSets h
    · rw [if_pos he]
      ext e
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
    · rw [if_neg he]
      ext e
      simp only [mem_filter, not_mem_empty, iff_false]
      exact fun h => he (h.2 ▸ h.1)
  rw [hsingleton]
  split_ifs <;> simp

/-- `C_r = X`, including zero on tuples with repeated vertices. -/
theorem codeg_full (h : State n r d) (x : Fin r → Fin n) :
    codeg (edgeSets h) r r x =
      if Function.Injective x then
        (if univ.image x ∈ edgeSets h then (1 : ℝ) else 0)
      else 0 := by
  by_cases hx : Function.Injective x
  · simp [codeg, hx, edgeCount_full h x hx]
  · simp [codeg, hx]

end CodegreeEndpoints
end RHM
