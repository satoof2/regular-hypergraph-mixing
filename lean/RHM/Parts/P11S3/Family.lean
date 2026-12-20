import RHM.Parts.P11S3.Lift
import RHM.Parts.P11S3.Descent
import RHM.Parts.P11S1

namespace RHM.Family
open Finset
variable {n r : ℕ} {S : Finset (Fin n)} {F G L B : EdgeFamily n} {x i j : Fin n}

def deg (F : EdgeFamily n) (i : Fin n) := (F.filter (fun e => i ∈ e)).card
def On (S : Finset (Fin n)) (r : ℕ) (F : EdgeFamily n) :=
  ∀ e ∈ F, e ⊆ S ∧ e.card = r
def Width (S : Finset (Fin n)) (F : EdgeFamily n) :=
  ∀ i ∈ S, ∀ j ∈ S, deg F i ≤ deg F j + 1
def join (x : Fin n) (L B : EdgeFamily n) := restore x L ∪ B

theorem On.avoids (h : On S r F) (hx : x ∉ S) : Avoids x F :=
  fun e he m => hx ((h e he).1 m)

theorem On.total (h : On S r F) : ∑ i, deg F i = F.card * r := by
  simp only [deg, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ F, r := by
      apply sum_congr rfl
      intro e he
      simp [sum_ite, (h e he).2]
    _ = _ := by simp

theorem On.active (h : On S r F) (hi : 0 < deg F i) : i ∈ S := by
  obtain ⟨e, he⟩ := card_pos.mp hi
  exact (h e (mem_filter.mp he).1).1 (mem_filter.mp he).2

def Move (F G : EdgeFamily n) (i j : Fin n) :=
  ∀ w, deg G w + (if w = i then 1 else 0) = deg F w + (if w = j then 1 else 0)

theorem changeEdge (h : On S r F) (_hi : i ∈ S) (hj : j ∈ S)
    (lt : deg F j < deg F i) :
    ∃ e ∈ F, i ∈ e ∧ j ∉ e ∧ insert j (e.erase i) ∉ F ∧
      let G := insert (insert j (e.erase i)) (F.erase e)
      On S r G ∧ G.card = F.card ∧ Move F G i j := by
  obtain ⟨e, he, ei, ej, ha⟩ := residual_of_degree_gt F i j lt
  refine ⟨e, he, ei, ej, ha, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | m
    · refine ⟨insert_subset hj ((erase_subset _ _).trans (h e he).1), ?_⟩
      rw [card_insert_of_not_mem (by simp [ej]), card_erase_add_one ei, (h e he).2]
    · exact h z (mem_erase.mp m).2
  · rw [card_insert_of_not_mem (by simp [ha]), card_erase_add_one he]
  · intro w
    have ij : i ≠ j := by rintro rfl; omega
    have eq := sum_erase_add F he (f := fun z => if w ∈ z then 1 else 0)
    dsimp only [deg]
    rw [card_filter, card_filter, sum_insert (by simp [ha])]
    by_cases wi : w = i
    · subst w
      simp [ij, ei] at eq ⊢
      omega
    by_cases wj : w = j
    · subst w
      simp [ij.symm, ej] at eq ⊢
      omega
    simp [wi, wj] at eq ⊢
    omega

theorem cross (hl : On S (r-1) L) (hb : On S r B) (hx : x ∉ S)
    (li : deg L j < deg L i) (bj : deg B i < deg B j) :
    ∃ M C, On S (r-1) M ∧ On S r C ∧ M.card = L.card ∧ C.card = B.card ∧
      Move L M i j ∧ Move B C j i ∧ FamilyStep (join x L B) (join x M C) ∧
      FamilyStep (join x M C) (join x L B) := by
  have si := hl.active (Nat.zero_le _ |>.trans_lt li)
  have sj := hb.active (Nat.zero_le _ |>.trans_lt bj)
  obtain ⟨e, he, ei, ej, ha, hm, cm, ml⟩ := changeEdge hl si sj li
  obtain ⟨f, hf, fj, fi, hc, hn, cn, mb⟩ := changeEdge hb sj si bj
  let a := insert j (e.erase i)
  let c := insert i (f.erase j)
  let M := insert a (L.erase e)
  let C := insert c (B.erase f)
  refine ⟨M, C, hm, hn, cm, cn, ml, mb, ?_⟩
  have aux (U V : EdgeFamily n) (hu : Avoids x U) (hv : Avoids x V)
      (u v : Finset (Fin n)) (mu : u ∈ U) (mv : v ∈ V)
      (p q : Fin n) (up : p ∈ u) (uq : q ∉ u) (vq : q ∈ v) (vp : p ∉ v)
      (na : insert q (u.erase p) ∉ U) (nc : insert p (v.erase q) ∉ V) :
      FamilyStep (join x U V) (join x (insert (insert q (u.erase p)) (U.erase u))
        (insert (insert p (v.erase q)) (V.erase v))) := by
    have xu := hu u mu
    have xv := hv v mv
    have xp : x ≠ p := by rintro rfl; contradiction
    have xq : x ≠ q := by rintro rfl; contradiction
    have out (z : Finset (Fin n)) (hz : x ∉ z) : z ∉ restore x U := by
      intro m
      obtain ⟨w, _, rfl⟩ := mem_image.mp m
      exact hz (mem_insert_self _ _)
    have skip (z : Finset (Fin n)) : insert x z ∉ V :=
      fun m => hv _ m (mem_insert_self _ _)
    refine ⟨insert x u, mem_union_left _ ((restore_mem hu xu).mpr mu),
      v, mem_union_right _ mv, p, mem_insert_of_mem up, q, vq, vp,
      by simp [xq.symm, uq], ?_⟩
    rw [erase_insert_of_ne xp, insert_comm q x]
    have xa : x ∉ insert q (u.erase p) := by simp [xq, xu]
    refine ⟨by simp [join, skip, restore_mem hu xa, na],
      fun m => (mem_union.mp m).elim (out _ (by simp [xp, xv])) nc, ?_⟩
    have er := restore_erase hu xu
    unfold join
    rw [show restore x (insert (insert q (u.erase p)) (U.erase u)) =
      insert (insert x (insert q (u.erase p))) (restore x (U.erase u)) by
        simp only [restore, image_insert], er, insert_union, union_insert,
      erase_union_distrib, erase_eq_of_not_mem (skip u), erase_union_distrib,
      erase_eq_of_not_mem (show v ∉ (restore x U).erase (insert x u) by simp [out v xv])]
  refine ⟨aux L B (hl.avoids hx) (hb.avoids hx) e f he hf i j ei ej fj fi ha hc, ?_⟩
  have ij : i ≠ j := by rintro rfl; omega
  have ae : insert i (a.erase j) = e := by simp [a, ej, ei]
  have cf : insert j (c.erase i) = f := by simp [c, fi, fj]
  have ea : e ≠ a := fun eq => ha (show a ∈ L from eq ▸ he)
  have fc : f ≠ c := fun eq => hc (show c ∈ B from eq ▸ hf)
  have rev := aux M C (hm.avoids hx) (hn.avoids hx) a c (mem_insert_self _ _)
    (mem_insert_self _ _) j i (mem_insert_self _ _) (by simp [a, ij])
    (mem_insert_self _ _) (by simp [c, ij.symm]) (by rw [ae]; simp [M, ea])
    (by rw [cf]; simp [C, fc])
  rw [ae, cf] at rev
  change a ∉ L at ha
  change c ∉ B at hc
  simpa [M, C, ha, hc, he, hf] using rev

end RHM.Family
