import RHM.Parts.P11S3.Cost

namespace RHM
open Finset
variable {n r d : ℕ}

/-- In a regular parent all ordinary degrees tie, so use the label order. -/
def regularTarget (x : Fin (n+1)) (r d : ℕ) : Fin (n+1) → ℕ :=
  x.insertNth (α := fun _ => ℕ) d
    (balancedAllocation (((r-1)*d) / n) (((r-1)*d) % n))

theorem balancedAllocation_total (q u : ℕ) (hu : u < n) :
    ∑ i : Fin n, balancedAllocation q u i = n*q + u := by
  have eq : univ.filter (fun i : Fin n => i.val < u) = Iio (⟨u, hu⟩ : Fin n) := by
    ext i
    simp [Fin.lt_def]
  unfold balancedAllocation
  rw [sum_add_distrib, ← sum_filter, eq]
  simp [Fin.card_Iio]

theorem regularTarget_spec (x : Fin (n+1)) (hn : 0 < n) (hr : 0 < r) (d : ℕ) :
    regularTarget x r d x = d ∧ (∑ w, regularTarget x r d w) = d*r ∧
    ∀ i j, x ≠ i → x ≠ j → regularTarget x r d j ≤ regularTarget x r d i + 1 := by
  refine ⟨by simp [regularTarget], ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ x]
    simp only [regularTarget, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [balancedAllocation_total _ _ (Nat.mod_lt _ hn), Nat.div_add_mod,
      Nat.sub_mul, one_mul, Nat.mul_comm r d]
    have := Nat.mul_le_mul_left d hr
    omega
  · intro i j xi xj
    induction i using x.succAboveCases with
    | x => contradiction
    | p i =>
      induction j using x.succAboveCases with
      | x => contradiction
      | p j =>
        simp only [regularTarget, Fin.insertNth_apply_succAbove, balancedAllocation]
        split_ifs <;> omega

theorem normalize_balanced (h : State (n+1) r d) (x : Fin (n+1))
    (hn : 0 < n) (hr : 0 < r) :
    ∃ k, SwitchPath LegalStep h (linkExcess x (regularTarget x r d) h) k ∧
      (∀ w, linkDegree x w k = regularTarget x r d w) ∧
      linkExcess x (regularTarget x r d) h ≤ (r-1)*d := by
  obtain ⟨hx, hs, width⟩ := regularTarget_spec x hn hr d
  obtain ⟨k, path, eq⟩ := normalize_counted h x _ hx hs width
  exact ⟨k, path, eq, linkExcess_bound h x _ hx⟩

end RHM
