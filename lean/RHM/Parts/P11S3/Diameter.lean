import RHM.Parts.P11S3.Induction

namespace RHM.Family
open Finset
variable {n r : ℕ} {S : Finset (Fin n)} {F G : EdgeFamily n} {x : Fin n}

theorem On.sub (h : On S r F) : F ⊆ powersetCard r S :=
  fun e m => mem_powersetCard.mpr (h e m)

private theorem swap_mem {e : Finset (Fin n)} {i j : Fin n}
    (he : e ∈ powersetCard r S) (hi : i ∈ e) (hj : j ∉ e) (sj : j ∈ S) :
    insert j (e.erase i) ∈ powersetCard r S := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp he
  refine mem_powersetCard.mpr ⟨insert_subset sj ((erase_subset _ _).trans sub), ?_⟩
  rw [card_insert_of_not_mem (by simp [hj]), card_erase_add_one hi, card]

theorem complete_le (r : ℕ) {i j : Fin n} (sj : j ∈ S) :
    deg (powersetCard r S) i ≤ deg (powersetCard r S) j := by
  by_contra! lt
  obtain ⟨e,he,hi,hj,no⟩ := residual_of_degree_gt _ _ _ lt
  exact no (swap_mem he hi hj sj)

theorem On.compl (_h : On S r F) : On S r (powersetCard r S \ F) :=
  fun _ m => mem_powersetCard.mp (mem_sdiff.mp m).1

theorem On.degree_compl (h : On S r F) (w : Fin n) :
    deg (powersetCard r S \ F) w + deg F w = deg (powersetCard r S) w := by
  have eq : (powersetCard r S \ F).filter (fun e => w ∈ e) =
      (powersetCard r S).filter (fun e => w ∈ e) \ F.filter (fun e => w ∈ e) := by
    ext e
    by_cases we : w ∈ e <;> simp [we]
  unfold deg
  rw [eq, card_sdiff_add_card_eq_card (filter_subset_filter _ h.sub)]

theorem complement_step (h : On S r F) (p : FamilyStep F G) :
    On S r G ∧ FamilyStep (powersetCard r S \ F) (powersetCard r S \ G) := by
  obtain ⟨e,he,f,hf,i,hi,j,hj,fi,ej,ha,hb,rfl⟩ := p
  let a := insert j (e.erase i)
  let b := insert i (f.erase j)
  have ij : i ≠ j := by rintro rfl; contradiction
  have ma : a ∈ powersetCard r S := swap_mem (h.sub he) hi ej ((h f hf).1 hj)
  have mb : b ∈ powersetCard r S := swap_mem (h.sub hf) hj fi ((h e he).1 hi)
  constructor
  · intro z hz
    simp only [mem_insert,mem_erase] at hz
    rcases hz with rfl | rfl | ⟨_,_,m⟩
    · exact mem_powersetCard.mp ma
    · exact mem_powersetCard.mp mb
    · exact h z m
  · refine ⟨a,mem_sdiff.mpr ⟨ma,ha⟩,b,mem_sdiff.mpr ⟨mb,hb⟩,
      j,mem_insert_self _ _,i,mem_insert_self _ _,by simp [b,ij.symm],by simp [a,ij],?_⟩
    have ae : insert i (a.erase j) = e := by simp [a,ej,hi]
    have bf : insert j (b.erase i) = f := by simp [b,fi,hj]
    rw [ae,bf]
    refine ⟨by simp [he],by simp [hf],?_⟩
    change powersetCard r S \ insert a (insert b ((F.erase e).erase f)) = _
    change a ∉ F at ha
    change b ∉ F at hb
    ext z
    by_cases ze : z = e
    · subst z
      have ea : e ≠ a := fun eq => ha (eq ▸ he)
      have eb : e ≠ b := fun eq => hb (eq ▸ he)
      simp [ea,eb,h.sub he]
    by_cases zf : z = f
    · subst z
      have fa : f ≠ a := fun eq => ha (eq ▸ hf)
      have fb : f ≠ b := fun eq => hb (eq ▸ hf)
      simp [fa,fb,h.sub hf]
    simp only [mem_sdiff, mem_insert, mem_erase, ze, zf]
    tauto

theorem complement_path {m : ℕ} (h : On S r F) (p : SwitchPath FamilyStep F m G) :
    On S r G ∧ SwitchPath FamilyStep (powersetCard r S \ F) m (powersetCard r S \ G) := by
  induction p with
  | nil => exact ⟨h,.nil⟩
  | snoc _ step ih =>
    obtain ⟨k,q⟩ := complement_step ih.1 step
    exact ⟨k,ih.2.snoc q⟩

theorem diameter (h : On S r F) (k : On S r G) (card : F.card = G.card)
    (degrees : deg F = deg G) (width : Width (S.erase x) F) :
    ∃ m, SwitchPath FamilyStep F m G ∧
      m ≤ r*(r-1)*min F.card (S.card.choose r - F.card) := by
  rcases le_total F.card (S.card.choose r - F.card) with le | le
  · rw [min_eq_left le]
    exact exceptional_bound h k card degrees width
  rw [min_eq_right le]
  have eq : deg (powersetCard r S \ F) = deg (powersetCard r S \ G) := by
    funext w
    have a := h.degree_compl w
    rw [degrees] at a
    exact Nat.add_right_cancel (a.trans (k.degree_compl w).symm)
  have wid : Width (S.erase x) (powersetCard r S \ F) := by
    intro i hi j hj
    have := width j hj i hi
    have := complete_le r (i := i) (mem_erase.mp hj).2
    have := h.degree_compl i
    have := h.degree_compl j
    omega
  obtain ⟨m,p,bd⟩ := exceptional_bound h.compl k.compl
    (by rw [card_sdiff h.sub,card_sdiff k.sub,card]) eq wid
  have path := (complement_path h.compl p).2
  rw [sdiff_sdiff_eq_self h.sub,sdiff_sdiff_eq_self k.sub] at path
  rw [card_sdiff h.sub,card_powersetCard] at bd
  exact ⟨m,path,bd⟩

/-- For positive rank equality of the degree vectors already fixes the size. -/
theorem prescribed_diameter (hr : 0 < r) (h : On S r F) (k : On S r G)
    (degrees : deg F = deg G) (width : Width (S.erase x) F) :
    ∃ m, SwitchPath FamilyStep F m G ∧
      m ≤ r*(r-1)*min F.card (S.card.choose r - F.card) := by
  have eq := h.total
  rw [degrees,k.total] at eq
  exact diameter h k (Nat.eq_of_mul_eq_mul_right hr eq.symm) degrees width

end RHM.Family
