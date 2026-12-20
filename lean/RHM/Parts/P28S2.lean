import RHM.Parts.P28S1

namespace RHM.Pairs
open Finset Codegree P17S1
noncomputable section
variable (s : Parameters)

theorem changed (x : X s) (a : AcceptedSwitch x) :
    ∃ p, psi s p x ≠ psi s p a.destination := by
  have ne : res a ≠ res a.flip := by
    intro e
    apply a.first_absent
    rw [← edge_mem]
    change insert a.proposal.v (res a) ∈ edgeSets x
    rw [e]
    change insert a.proposal.v (a.proposal.second.val.erase a.proposal.v) ∈ edgeSets x
    rw [insert_erase a.proposal.v_mem,edge_mem]
    exact a.proposal.second_mem
  obtain ⟨j,hj⟩ := not_forall.mp (mt Finset.ext ne)
  let i := a.proposal.u
  have hij : i ≠ j := by
    rintro rfl
    exact hj (iff_of_false (mem_residuals.mp (mem_filter.mp (exclusive a)).1).1
      (mem_residuals.mp (mem_filter.mp (exclusive a.flip)).1).2.1)
  have ch : entry s x i j ≠ entry s a.destination i j := by
    simp only [entry,if_neg hij,Y,dest_eq]
    intro eq
    have eq := congrArg (fun t => t + center s) eq
    simp only [sub_add_cancel] at eq
    have t := exchange_change a.proposal.vertices_ne (exclusive a) (exclusive a.flip)
      (I := {i,j}) (by simp [i])
    have u : edgeCount (edgeSets x) {i,j} =
        edgeCount (swapFamily (edgeSets x) (insert i (res a)) (insert a.proposal.v (res a.flip))
        (insert a.proposal.v (res a)) (insert i (res a.flip))) {i,j} := by exact_mod_cast eq
    change (edgeCount (edgeSets x) {i,j} : ℤ) - _ =
      (if ({i,j} : Finset _).erase i ⊆ res a then 1 else 0) -
      (if ({i,j} : Finset _).erase i ⊆ res a.flip then 1 else 0) at t
    rw [u,sub_self] at t
    by_cases ha : j ∈ res a <;> by_cases hb : j ∈ res a.flip <;>
      simp [ha,hb,hij] at hj t
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨⟨(i,j),h⟩,ch⟩
  · rw [symm s x,symm s a.destination] at ch
    exact ⟨⟨(j,i),h⟩,ch⟩

def H₀ := ∑ p, inner (psi s p) (psi s p)

theorem mass_pos (hs : Feasible s) : 0 < H₀ s := by
  obtain ⟨x,y,h⟩ := hs.two_states
  have hr := hs.uniformity
  have ha : ∃ z : X s, Nonempty (AcceptedSwitch z) := by
    by_contra! hh
    exact h (constant_of_switch_invariant (by omega) id (fun z a => False.elim (hh z ⟨a⟩)) x y)
  obtain ⟨z,⟨a⟩⟩ := ha
  obtain ⟨p,hp⟩ := changed s z a
  have ex : ∃ u, psi s p u ≠ 0 := by
    by_contra! he
    exact hp ((he _).trans (he _).symm)
  obtain ⟨u,hu⟩ := ex
  letI : Nonempty (X s) := ⟨u⟩
  unfold H₀ inner mean
  refine sum_pos' (fun _ _ => div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity))
    ⟨p,mem_univ _,div_pos ?_ (by positivity)⟩
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨u,mem_univ _,mul_self_pos.mpr hu⟩

/-- Each unordered pair contributes both choices of the moving vertex. -/
lemma ordered {n : ℕ} (F : Fin n → Fin n → ℝ) (h : ∀ i, F i i = 0) :
    (∑ p : Pair n, (F p.val.1 p.val.2 + F p.val.2 p.val.1)) = ∑ i, ∑ j, F i j := by
  let t := univ.filter fun p : Fin n × Fin n => p.1 < p.2
  rw [← sum_subtype t (by intro p; simp [t]) (fun p => F p.1 p.2 + F p.2 p.1)]
  unfold t
  rw [sum_filter,Fintype.sum_prod_type]
  have split (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0) := by split <;> simp
  simp only [split, sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with a|a|a
  · simp [a,not_lt_of_ge a.le]
  · subst j; simp [h]
  · simp [a,not_lt_of_ge a.le]

/-- Complete graph comparison on the vertices other than the fixed endpoint. -/
lemma compare {n : ℕ} (t : Finset (Fin n)) (u : Fin n → ℝ) (b : Fin n → Fin n → ℝ)
    (q : ℝ) (hq : 0 ≤ q) (hb : ∀ i j, b i j = b j i) (hu : ∀ i j, b i j ≤ q) :
    (∑ i ∈ t, u i * ∑ j ∈ t, b i j * (u i - u j)) ≤
      (n:ℝ) * q * ∑ i ∈ t, u i ^ 2 := by
  let E (w : Fin n → Fin n → ℝ) := ∑ i ∈ t, u i * ∑ j ∈ t, w i j * (u i - u j)
  have dbl (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i) :
      2 * E w = ∑ i ∈ t, ∑ j ∈ t, w i j * (u i - u j)^2 := by
    unfold E
    rw [two_mul]
    simp only [mul_sum]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hw j i]
    ring
  refine le_trans (b := E (fun _ _ => q)) ?_ ?_
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    change 2 * E b ≤ _
    rw [dbl b hb,dbl _ (fun _ _ => rfl)]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hu i j) (sq_nonneg _)
  · have eq : E (fun _ _ => q) = (t.card:ℝ)*q*(∑ i ∈ t, u i^2) - q*(∑ i ∈ t, u i)^2 := by
      unfold E
      simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub]
      rw [show q*(∑ i ∈ t, u i)^2 = (∑ i ∈ t, u i)*(q*(∑ i ∈ t, u i)) by ring,
        sum_mul,mul_sum (a := (t.card:ℝ)*q),← sum_sub_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine (sub_le_self _ (by positivity)).trans ?_
    have hn : (t.card:ℝ) ≤ n := by exact_mod_cast (show t.card ≤ n by simpa using card_le_univ t)
    gcongr


def column {n : ℕ} (b u : Fin n → Fin n → ℝ) (i j : Fin n) :=
  ∑ k ∈ univ.erase j, b i k * (u i j - u k j)

def Q {n : ℕ} (b u : Fin n → Fin n → ℝ) (p : Pair n) :=
  column b u p.val.1 p.val.2 + column b u p.val.2 p.val.1

theorem form {n : ℕ} (u b : Fin n → Fin n → ℝ)
    (hd : ∀ i, u i i = 0) (he : ∀ i j, u i j = u j i)
    (q : ℝ) (hq : 0 ≤ q) (hb : ∀ i j, b i j = b j i) (hu : ∀ i j, b i j ≤ q) :
    (∑ p : Pair n, u p.val.1 p.val.2 * Q b u p) ≤
      2 * ((n:ℝ) * q) * ∑ p : Pair n, u p.val.1 p.val.2 ^ 2 := by
  have e := ordered (fun i j => u i j * column b u i j) (by simp [hd])
  have f := ordered (fun i j => u i j ^ 2) (by simp [hd])
  dsimp only at e f
  calc
    _ = ∑ i, ∑ j, u i j * column b u i j := by
      rw [← e]
      exact sum_congr rfl fun p _ => by rw [Q,mul_add,he p.val.2 p.val.1]
    _ ≤ (n:ℝ)*q * ∑ i, ∑ j, u i j ^ 2 := by
      rw [sum_comm,sum_comm (f := fun i j => u i j ^ 2),mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => u i j ^ 2) (mem_univ j)]
      simp only [hd,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0)]
      exact compare (univ.erase j) (fun i => u i j) b q hq hb hu
    _ = _ := by
      rw [← f,mul_comm 2,mul_assoc ((n:ℝ)*q) 2]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by rw [he p.val.2 p.val.1,two_mul]

def links (x : X s) (i k : Fin s.n) : ℝ := hLink (edgeSets x) s.r i k

lemma column_eq (x : X s) (i j : Fin s.n) (h : i ≠ j) :
    column (links s x) (entry s x) i j =
      ∑ k ∈ univ \ ({i,j} : Finset _), links s x i k * (Y {i,j} x - Y {k,j} x) := by
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨h,mem_univ _⟩
  have e : univ \ ({i,j} : Finset _) = (univ.erase j).erase i := by
    ext k; simp
  rw [column,e,← add_sum_erase _ _ hi,sub_self,mul_zero,zero_add]
  refine sum_congr rfl fun k hk => ?_
  simp [entry,h,ne_of_mem_erase (mem_of_mem_erase hk)]

/-- The unscaled form of codegree_drift, before the normalization of C. -/
theorem drift (hs : Feasible s) (x : X s) (p : Pair s.n) :
    laplacian s.A (paperKernel s) (psi s p) x = Q (links s x) (entry s x) p := by
  obtain ⟨⟨i,j⟩,hp⟩ := p
  have h : i ≠ j := ne_of_lt hp
  have ha := s.A_pos hs x
  trans laplacian s.A (paperKernel s) (Y {i,j}) x
  · rw [lap_sum s ha,lap_sum s ha]
    simp [psi,entry,h]
  rw [drift_Y s ha,sum_insert (by simpa using h : i ∉ ({j} : Finset _)),sum_singleton]
  change _ = column _ _ i j + column _ _ j i
  rw [column_eq s x i j h,column_eq s x j i h.symm,pair_comm j i]
  rw [show ({i,j} : Finset _).erase i = {j} by simp [h],
    show ({i,j} : Finset _).erase j = {i} by rw [pair_comm]; simp [h.symm]]
  rfl

theorem pointwise (hs : Feasible s) (x : X s) :
    (∑ p, psi s p x * laplacian s.A (paperKernel s) (psi s p) x) ≤
      2 * (s.N:ℝ) * ∑ p, psi s p x ^ 2 := by
  simp_rw [drift s hs]
  rw [Parameters.N,Nat.cast_mul]
  apply form (entry s x) (links s x) (by simp [entry]) (symm s x) _ (by positivity)
  · intro i j
    by_cases h : i = j
    · rw [h]
    exact congrArg Nat.cast (state_hLink_symm x h)
  · exact fun i j => Nat.cast_le.mpr (state_hLink_le x i j)


/-- The manuscript uses Q b u / n. The raw sum is convenient for the original clock. -/
lemma form_mono {n : ℕ} (u b c : Fin n → Fin n → ℝ)
    (hd : ∀ i, u i i = 0) (he : ∀ i j, u i j = u j i)
    (hb : ∀ i j, b i j = b j i) (hc : ∀ i j, c i j = c j i)
    (h : ∀ i j, b i j ≤ c i j) :
    (∑ p : Pair n, u p.val.1 p.val.2 * Q b u p) ≤
    (∑ p : Pair n, u p.val.1 p.val.2 * Q c u p) := by
  have l := form u (fun i j => b i j - c i j) hd he 0 le_rfl
    (by intro i j; dsimp only; rw [hb i j,hc i j]) (fun i j => sub_nonpos.mpr (h i j))
  have e (p : Pair n) : Q (fun i j => b i j - c i j) u p = Q b u p - Q c u p := by
    simp only [Q,column,sub_mul,sum_sub_distrib]
    ring
  simp only [e,mul_sub,sum_sub_distrib,mul_zero,zero_mul] at l
  exact sub_nonpos.mp l

theorem normalized_form (hs : Feasible s) (x : X s) (u : Fin s.n → Fin s.n → ℝ)
    (hd : ∀ i, u i i = 0) (he : ∀ i j, u i j = u j i) :
    let B := fun b => (∑ p : Pair s.n, u p.val.1 p.val.2 * Q b u p) / s.n
    0 ≤ B (w s x) ∧ B (w s x) ≤ B (fun _ _ => 1) ∧
      B (fun _ _ => 1) ≤ 2 * ∑ p : Pair s.n, u p.val.1 p.val.2 ^ 2 := by
  obtain ⟨hn,hq⟩ := sizes s hs
  have hw (i j) : w s x i j = w s x j i := by
    by_cases e : i = j
    · rw [e]
    simp only [w,state_hLink_symm x e]
  have le (i j) : w s x i j ≤ 1 := by
    rw [w,div_le_iff₀ (by positivity),one_mul]
    exact Nat.cast_le.mpr (state_hLink_le x i j)
  dsimp only
  refine ⟨?_,div_le_div_of_nonneg_right (form_mono u _ _ hd he hw (fun _ _ => rfl) le)
    (by positivity),?_⟩
  · have l := form_mono u (fun _ _ => 0) _ hd he (fun _ _ => rfl) hw
      (by intros; unfold w; positivity)
    simp only [Q,column,zero_mul,sum_const_zero,add_zero,mul_zero] at l
    exact div_nonneg l (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    refine (form u (fun _ _ => 1) hd he 1 (by norm_num) (fun _ _ => rfl)
      (fun _ _ => le_rfl)).trans_eq ?_
    ring

theorem normalized_drift (hs : Feasible s) (x : X s) (p : Pair s.n) :
    scaledLaplacian s.A s.N (paperKernel s) (psi s p) x =
      Q (w s x) (entry s x) p / s.n := by
  rw [scaledLaplacian,drift s hs,Parameters.N,Nat.cast_mul]
  simp only [Q,column,links,w,div_mul_eq_mul_div,← sum_div,← add_div]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

end
end RHM.Pairs
