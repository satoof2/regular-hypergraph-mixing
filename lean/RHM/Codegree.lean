import RHM.Seats
import RHM.Parts.CodegreeEndpoints

/-! Bridges from accepted switches to the codegree calculation. -/
namespace RHM.Codegree

open Finset P17S1 P17S2

variable {n r d : ℕ}

/-- The two selected vertices fall in exactly one of four membership classes. -/
theorem selected_vertices_cases (h : State n r d) (a : AcceptedSwitch h)
    (I : Finset (Fin n)) :
    (a.proposal.u ∈ I ∧ a.proposal.v ∈ I) ∨
    (a.proposal.u ∈ I ∧ a.proposal.v ∉ I) ∨
    (a.proposal.u ∉ I ∧ a.proposal.v ∈ I) ∨
    (a.proposal.u ∉ I ∧ a.proposal.v ∉ I) := by
  by_cases hu : a.proposal.u ∈ I <;> by_cases hv : a.proposal.v ∈ I <;> simp [hu, hv]

/-- Both selected vertices inside or both outside give zero in the exclusive-residual model. -/
theorem exclusive_change_zero (h : State n r d) {i j : Fin n} (hij : i ≠ j)
    {A B : Finset (Fin n)}
    (hA : A ∈ exclusiveLinks (edgeSets h) r i j)
    (hB : B ∈ exclusiveLinks (edgeSets h) r j i)
    {I : Finset (Fin n)} (hI : (i ∈ I ↔ j ∈ I)) :
    (edgeCount (edgeSets h) I : ℤ) -
      edgeCount (swapFamily (edgeSets h) (insert i A) (insert j B)
        (insert j A) (insert i B)) I = 0 := by
  rw [exchange_change_zero hij hA hB hI]
  ring

/-- Reversing an accepted orientation exchanges the selected vertices. -/
theorem flip_selected (h : State n r d) (a : AcceptedSwitch h) :
    a.flip.proposal.u = a.proposal.v ∧ a.flip.proposal.v = a.proposal.u :=
  ⟨rfl, rfl⟩

/-- The two accepted orientations have the same destination and are distinct. -/
theorem flip_multiplicity (h : State n r d) (a : AcceptedSwitch h) :
    a.flip.destination = a.destination ∧ a.flip ≠ a :=
  ⟨AcceptedSwitch.flip_destination a, AcceptedSwitch.flip_ne a⟩

/-- The seat Laplacian divided by `N` is the paper's normalized generator. -/
theorem normalized_seat_laplacian (s : Parameters) (hA : 0 < s.A)
    (f : State s.n s.r s.d → ℝ) (x : Seats.Configuration
      (n := s.n) (q := s.d) (k := k) (r := s.r)) :
    Seats.L f x / (s.N : ℝ) =
      scaledLaplacian s.A (s.N : ℝ) (paperKernel s) f
        (P12S1.family x.val x.property) := by
  rw [Seats.L_eq_laplacian s hA]
  rfl

end RHM.Codegree

namespace RHM.Codegree
open Finset P17S1
noncomputable section
variable {n r d : ℕ} {x : State n r d}

theorem edge_mem (e : Edge n r) : e.val ∈ edgeSets x ↔ e ∈ x.val := by
  exact mem_map' (Function.Embedding.subtype _) (a := e)

def res (a : AcceptedSwitch x) := a.proposal.first.val.erase a.proposal.u

theorem exclusive (a : AcceptedSwitch x) :
    res a ∈ exclusiveLinks (edgeSets x) r a.proposal.u a.proposal.v := by
  refine mem_filter.mpr ⟨mem_residuals.mpr ⟨not_mem_erase _ _,
    fun h => a.proposal.v_out (mem_of_mem_erase h), ?_⟩, ?_, ?_⟩
  · rw [res, card_erase_of_mem a.proposal.u_mem, a.proposal.first.property]
  · rw [res, insert_erase a.proposal.u_mem, edge_mem]
    exact a.proposal.first_mem
  · exact fun h => a.first_absent ((edge_mem a.proposal.newFirst).mp h)

theorem dest_eq (a : AcceptedSwitch x) :
    edgeSets a.destination = swapFamily (edgeSets x)
      (insert a.proposal.u (res a)) (insert a.proposal.v (res a.flip))
      (insert a.proposal.v (res a)) (insert a.proposal.u (res a.flip)) := by
  change a.proposal.updated.map (Function.Embedding.subtype _) = _
  have hv : insert a.proposal.v (res a.flip) = a.proposal.second.val :=
    insert_erase a.proposal.v_mem
  rw [hv, res, insert_erase a.proposal.u_mem, OrientedSwitch.updated,
    map_insert, map_insert, map_erase, map_erase]
  rfl

theorem realize {i j : Fin n} (hne : i ≠ j) {A B : Finset (Fin n)}
    (ha : A ∈ exclusiveLinks (edgeSets x) r i j)
    (hb : B ∈ exclusiveLinks (edgeSets x) r j i) :
    ∃ a : AcceptedSwitch x, (a.proposal.u = i ∧ a.proposal.v = j) ∧
      (res a, res a.flip) = (A,B) := by
  obtain ⟨ra,ma,na⟩ := mem_filter.mp ha
  obtain ⟨rb,mb,nb⟩ := mem_filter.mp hb
  obtain ⟨ia,ja,-⟩ := mem_residuals.mp ra
  obtain ⟨jb,ib,-⟩ := mem_residuals.mp rb
  let e : Edge n r := ⟨_, edgeSets_card x _ ma⟩
  let f : Edge n r := ⟨_, edgeSets_card x _ mb⟩
  have hi : i ∈ e.val := mem_insert_self _ _
  have ho : i ∉ f.val := by simp [f,hne,ib]
  let t : OrientedSwitch n r d x := ⟨e,f,(edge_mem e).mp ma,(edge_mem f).mp mb,
    fun h => ho (h ▸ hi),i,j,hi,mem_insert_self _ _,ho,by simp [e,hne.symm,ja]⟩
  have ea : e.val.erase i = A := erase_insert ia
  have eb : f.val.erase j = B := erase_insert jb
  have h1 : t.newFirst ∉ x.val := by
    rw [← edge_mem]
    change insert j (e.val.erase i) ∉ _
    rwa [ea]
  have h2 : t.newSecond ∉ x.val := by
    rw [← edge_mem]
    change insert i (f.val.erase j) ∉ _
    rwa [eb]
  exact ⟨⟨t,h1,h2⟩,⟨rfl,rfl⟩,Prod.ext ea eb⟩


def Y (I : Finset (Fin n)) (x : State n r d) : ℝ := edgeCount (edgeSets x) I

theorem fixed_sum (I : Finset (Fin n)) {i j : Fin n} (hi : i ∈ I) (hj : j ∉ I) :
    (∑ a : AcceptedSwitch x with a.proposal.u = i ∧ a.proposal.v = j,
      (Y I x - Y I a.destination)) =
    hLink (edgeSets x) r i j * (Y I x - Y (insert j (I.erase i)) x) := by
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  have eq := congrArg (fun z : ℤ => (z : ℝ)) (state_exchange_sum x ne hi hj)
  dsimp only at eq
  push_cast at eq
  unfold Y
  rw [← eq, ← sum_product']
  refine sum_bij (fun a _ => (res a,res a.flip)) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,rfl,rfl⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨exclusive a,exclusive a.flip⟩
  · intro a ha b hb e
    obtain ⟨_,rfl,rfl⟩ := mem_filter.mp ha
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hb
    have recover (c : AcceptedSwitch x) :
        insert c.proposal.u (res c) = c.proposal.first.val := insert_erase c.proposal.u_mem
    apply AcceptedSwitch.key_injective
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Prod.ext hu.symm hv.symm))
    · exact (recover a).symm.trans ((congrArg₂ insert hu.symm (congrArg Prod.fst e)).trans (recover b))
    · exact (recover a.flip).symm.trans
        ((congrArg₂ insert hv.symm (congrArg Prod.snd e)).trans (recover b.flip))
  · rintro ⟨A,B⟩ h
    obtain ⟨a,ha,he⟩ := realize ne (mem_product.mp h).1 (mem_product.mp h).2
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩
  · intro a ha
    obtain ⟨_,rfl,rfl⟩ := mem_filter.mp ha
    rw [dest_eq]


theorem lap_sum (s : Parameters) (hA : 0 < s.A) (f : State s.n s.r s.d → ℝ)
    (z : State s.n s.r s.d) :
    laplacian s.A (paperKernel s) f z =
      (∑ a : AcceptedSwitch z, (f z - f a.destination)) / 2 := by
  classical
  have row : ∀ w, ∑ y, paperKernel s w y = 1 :=
    proposalKernel_row_sum acceptedMove (1 / (2 * s.A))
  have count (y : State s.n s.r s.d) :
      proposalCount acceptedMove z y =
      (univ.filter (fun a : AcceptedSwitch z => a.destination = y)).card := by
    symm
    refine card_bij (fun a _ => a.key) ?_ (fun _ _ _ _ e => AcceptedSwitch.key_injective e) ?_
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _, (acceptedMove_eq_some_iff ..).mpr
        ⟨a,rfl,(mem_filter.mp ha).2⟩⟩
    · intro p hp
      obtain ⟨a,e,h⟩ := (acceptedMove_eq_some_iff ..).mp (mem_filter.mp hp).2
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
  rw [laplacian_eq_sum_differences _ row,mul_sum,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  calc
    _ = ∑ y, ∑ a : AcceptedSwitch z, if a.destination = y then f z - f y else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      by_cases e : z = y
      · simp [← e]
      unfold paperKernel switchKernel
      rw [proposalKernel_offdiag _ _ e,count]
      field_simp
      ring
    _ = _ := by rw [sum_comm]; simp

def cross (I : Finset (Fin n)) (a : AcceptedSwitch x) : ℝ :=
  if a.proposal.u ∈ I ∧ a.proposal.v ∉ I then Y I x - Y I a.destination else 0

theorem split_change (I : Finset (Fin n)) (a : AcceptedSwitch x) :
    Y I x - Y I a.destination = cross I a + cross I a.flip := by
  have zero (h : a.proposal.u ∈ I ↔ a.proposal.v ∈ I) : Y I a.destination = Y I x := by
    unfold Y
    rw [dest_eq, exchange_change_zero a.proposal.vertices_ne (exclusive a) (exclusive a.flip) h]
  unfold cross
  rw [(flip_selected x a).1,(flip_selected x a).2,a.flip_destination]
  by_cases u : a.proposal.u ∈ I <;> by_cases v : a.proposal.v ∈ I <;>
    simp [u,v] <;> exact sub_eq_zero.mpr (zero (by simp [u,v])).symm


theorem drift_Y (s : Parameters) (hA : 0 < s.A) (z : State s.n s.r s.d)
    (I : Finset (Fin s.n)) :
    laplacian s.A (paperKernel s) (Y I) z =
      ∑ i ∈ I, ∑ j ∈ univ \ I, (hLink (edgeSets z) s.r i j : ℝ) *
        (Y I z - Y (insert j (I.erase i)) z) := by
  have flip : (∑ a : AcceptedSwitch z, cross I a.flip) = ∑ a : AcceptedSwitch z, cross I a :=
    Equiv.sum_comp (⟨AcceptedSwitch.flip, AcceptedSwitch.flip, AcceptedSwitch.flip_flip,
      AcceptedSwitch.flip_flip⟩ : AcceptedSwitch z ≃ AcceptedSwitch z) (cross I)
  rw [lap_sum s hA]
  simp_rw [split_change I, sum_add_distrib, flip, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  symm
  calc
    _ = ∑ i ∈ I, ∑ j ∈ univ \ I, ∑ a : AcceptedSwitch z,
        if a.proposal.u = i ∧ a.proposal.v = j then Y I z - Y I a.destination else 0 := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [← sum_filter, fixed_sum I hi (mem_sdiff.mp hj).2]
    _ = _ := by
      simp_rw [sum_comm (s := univ \ I) (t := univ)]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have inner (i : Fin s.n) :
          (∑ j ∈ univ \ I, if a.proposal.u = i ∧ a.proposal.v = j then
            Y I z - Y I a.destination else 0) =
          if a.proposal.u = i then (if a.proposal.v ∉ I
            then Y I z - Y I a.destination else 0) else 0 := by
        by_cases e : a.proposal.u = i
        · simp only [e,true_and,sum_ite_eq,mem_sdiff,mem_univ,true_and]
          simp
        · simp [e]
      simp_rw [inner]
      rw [sum_ite_eq]
      by_cases u : a.proposal.u ∈ I <;> simp [cross,u]

def C (l : ℕ) (I : Finset (Fin n)) (x : State n r d) : ℝ :=
  ((r-l).factorial : ℝ) / (n:ℝ)^(r-l) * Y I x

def w (s : Parameters) (z : State s.n s.r s.d) (i j : Fin s.n) : ℝ :=
  hLink (edgeSets z) s.r i j / (s.q : ℝ)

def K (s : Parameters) (z : State s.n s.r s.d) (u : Fin s.n → ℝ) (i : Fin s.n) :=
  (∑ j, w s z i j * (u i - u j)) / s.n

theorem codegree_drift (s : Parameters) (hA : 0 < s.A) (z : State s.n s.r s.d)
    (l : ℕ) (I : Finset (Fin s.n)) :
    scaledLaplacian s.A s.N (paperKernel s) (C l I) z =
      ∑ i ∈ I, (∑ j ∈ univ \ I, w s z i j *
        (C l I z - C l (insert j (I.erase i)) z)) / s.n := by
  let c := ((s.r-l).factorial : ℝ) / (s.n:ℝ)^(s.r-l)
  have lin : laplacian s.A (paperKernel s) (C l I) z =
      c * laplacian s.A (paperKernel s) (Y I) z := by
    rw [lap_sum s hA, lap_sum s hA, ← mul_div_assoc, mul_sum]
    simp [C,c,mul_sub]
  have sum_div (t : Finset (Fin s.n)) (f : Fin s.n → ℝ) (b : ℝ) :
      (∑ i ∈ t, f i) / b = ∑ i ∈ t, f i / b := by simp only [div_eq_mul_inv,sum_mul]
  rw [scaledLaplacian,lin,drift_Y s hA,Parameters.N,Nat.cast_mul,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_div,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [C,c,w,div_eq_mul_inv,mul_inv_rev]
  ring
end
end RHM.Codegree

namespace RHM.Codegree
open Finset P17S1 P17S2
variable {n r d m : ℕ}

theorem C_image (z : State n r d) {v : Fin m → Fin n} (hv : Function.Injective v) :
    C m (univ.image v) z = codeg (edgeSets z) r m v := by
  simp [C,Y,codeg,hv]
  ring

theorem marginal (z : State n r d) (hm : m+1 ≤ r) (hn : 0 < n)
    (p : Fin (m+1)) (v : Fin m → Fin n) (hv : Function.Injective v) :
    (∑ j, codeg (edgeSets z) r (m+1) (Fin.insertNth p j v)) / (n : ℝ) =
      C m (univ.image v) z := by
  rw [C_image z hv]
  exact state_codeg_marginal z hm hn p v

export RHM.CodegreeEndpoints (codeg_one_eq_p codeg_full)

theorem w_diag (s : Parameters) (z : State s.n s.r s.d) (i : Fin s.n) :
    w s z i i = 0 := by
  simp [w,hLink,exclusiveLinks]
end RHM.Codegree

namespace RHM.Codegree
open Finset P12S1

theorem seat_codegree_drift (s : Parameters) (hA : 0 < s.A)
    (x : SimpleArr s.n s.d k s.r) (l : ℕ) (I : Finset (Fin s.n)) :
    Seats.L (C l I) x / s.N =
      ∑ i ∈ I, (∑ j ∈ univ \ I, w s (family x.val x.property) i j *
        (C l I (family x.val x.property) -
          C l (insert j (I.erase i)) (family x.val x.property))) / s.n := by
  rw [normalized_seat_laplacian s hA, codegree_drift s hA]

end RHM.Codegree
