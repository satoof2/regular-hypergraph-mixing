import RHM.Parts.P11S3.Family
namespace RHM.Family
open Finset
variable {n r l b : ℕ} {S : Finset (Fin n)} {F G L B M C : EdgeFamily n}
    {x i j : Fin n} {D : Fin n → ℕ}

/-- Feasible splits with prescribed child sizes and combined degrees. -/
structure Split (S : Finset (Fin n)) (r l b : ℕ) (D : Fin n → ℕ)
    (L B : EdgeFamily n) : Prop where
  left : On S (r-1) L
  right : On S r B
  cl : L.card = l
  cb : B.card = b
  total : ∀ w, deg L w + deg B w = D w

def energy (F : EdgeFamily n) := ∑ w, deg F w ^ 2

theorem Move.energy_eq (m : Move F G i j) (ij : i ≠ j) :
    energy G + 2 * deg F i = energy F + (2 * deg F j + 2) := by
  have pt (w : Fin n) : deg G w ^ 2 + (if w = i then 2 * deg F i else 0) =
      deg F w ^ 2 + (if w = j then 2 * deg F j + 1 else 0) +
        (if w = i then 1 else 0) := by
    have h := m w
    by_cases wi : w = i
    · subst w
      simp [ij] at h ⊢
      rw [← h]
      ring
    by_cases wj : w = j
    · subst w
      simp [ij.symm] at h ⊢
      rw [h]
      ring
    simp [wi, wj] at h ⊢
    rw [h]
  have eq := sum_congr (s₁ := univ) rfl (fun w _ => pt w)
  simp [sum_add_distrib, ← add_assoc, energy] at eq ⊢
  omega

theorem Split.transfer (h : Split S r l b D L B) (hx : x ∉ S)
    (li : deg L j < deg L i) (bj : deg B i < deg B j) :
    ∃ M C, Split S r l b D M C ∧ Move L M i j ∧ Move B C j i ∧
      FamilyStep (join x L B) (join x M C) ∧ FamilyStep (join x M C) (join x L B) := by
  obtain ⟨M,C,hm,hc,cm,cc,ml,mb,p,q⟩ := cross h.left h.right hx li bj
  refine ⟨M,C,⟨hm,hc,cm.trans h.cl,cc.trans h.cb,?_⟩,ml,mb,p,q⟩
  intro w
  have := h.total w
  have a := ml w
  have z := mb w
  omega

theorem Split.balanced (h : Split S r l b D L B) (hx : x ∉ S)
    (hd : ∀ i ∈ S, ∀ j ∈ S, D i ≤ D j + 1) :
    ∃ M C, Split S r l b D M C ∧ Width S M ∧ Width S C := by
  classical
  let T := univ.filter (fun p : EdgeFamily n × EdgeFamily n => Split S r l b D p.1 p.2)
  have ne : T.Nonempty := ⟨(L,B), mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨M,C⟩, m, best⟩ := exists_min_image T (fun p => energy p.1 + energy p.2) ne
  have k : Split S r l b D M C := (mem_filter.mp m).2
  have stop (i j : Fin n) (li : deg M j < deg M i) (bj : deg C i < deg C j) :
      deg M i + deg C j ≤ deg M j + deg C i + 2 := by
    obtain ⟨U,V,t,ml,mb,_⟩ := k.transfer hx li bj
    have ij : i ≠ j := by rintro rfl; omega
    have le : energy M + energy C ≤ energy U + energy V :=
      best (U,V) (mem_filter.mpr ⟨mem_univ _, t⟩)
    have := ml.energy_eq ij
    have := mb.energy_eq ij.symm
    omega
  refine ⟨M,C,k,?_,?_⟩
  · intro i hi j hj
    have := hd i hi j hj
    have := k.total i
    have := k.total j
    by_contra bad
    have := stop i j (by omega) (by omega)
    omega
  · intro i hi j hj
    have := hd i hi j hj
    have := k.total i
    have := k.total j
    by_contra bad
    have := stop j i (by omega) (by omega)
    omega

def excess (L M : EdgeFamily n) := ∑ w, (deg L w - deg M w)

theorem Split.normalize (hx : x ∉ S) (k : Split S r l b D M C)
    (wm : Width S M) (wc : Width S C) (h : Split S r l b D L B) :
    ∃ U V, Split S r l b D U V ∧ deg U = deg M ∧ deg V = deg C ∧
      SwitchPath FamilyStep (join x L B) (excess L M) (join x U V) ∧
      SwitchPath FamilyStep (join x U V) (excess L M) (join x L B) := by
  suffices ∀ t L B, Split S r l b D L B → excess L M = t →
      ∃ U V, Split S r l b D U V ∧ deg U = deg M ∧ deg V = deg C ∧
        SwitchPath FamilyStep (join x L B) t (join x U V) ∧
        SwitchPath FamilyStep (join x U V) t (join x L B) from this _ L B h rfl
  intro t
  induction t with
  | zero =>
    intro A E a hz
    have le (w : Fin n) : deg A w ≤ deg M w :=
      Nat.sub_eq_zero_iff_le.mp (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
        |>.mp hz w (mem_univ w))
    have eq : deg A = deg M := by
      funext w
      by_contra ne
      have lt := sum_lt_sum (s := univ) (fun i _ => le i)
        ⟨w, mem_univ w, lt_of_le_of_ne (le w) ne⟩
      rw [a.left.total,k.left.total,a.cl,k.cl] at lt
      omega
    refine ⟨A,E,a,eq,?_,.nil,.nil⟩
    funext w
    have ha := a.total w
    rw [eq] at ha
    have := k.total w
    omega
  | succ t ih =>
    intro A E a hz
    have hs : ∑ w, deg A w = ∑ w, deg M w := by
      rw [a.left.total,k.left.total,a.cl,k.cl]
    obtain ⟨i,j,hi,hj,ij⟩ := excess_deficit_vertices (deg A) (deg M) hs
      (show 0 < excess A M by omega)
    have si := a.left.active ((Nat.zero_le _).trans_lt hi)
    have sj := k.left.active ((Nat.zero_le _).trans_lt hj)
    have wi := wm j sj i si
    have wj := wc i si j sj
    have := a.total i
    have := a.total j
    have := k.total i
    have := k.total j
    obtain ⟨P,Q,z,move,_,p,q⟩ := a.transfer (i := i) (j := j) hx (by omega) (by omega)
    have drop : excess P M + 1 = excess A M :=
      excess_sum_drop _ _ _ i j ij hi hj move
    obtain ⟨U,V,u,du,dv,fwd,rev⟩ := ih P Q z (by omega)
    refine ⟨U,V,u,du,dv,?_,rev.snoc q⟩
    rw [Nat.add_comm]
    exact (SwitchPath.snoc .nil p).append fwd

theorem Split.bound (h : Split S r l b D L B) (M : EdgeFamily n) :
    excess L M ≤ (r-1)*l := by
  unfold excess
  apply le_trans (sum_le_sum (fun w _ => Nat.sub_le (deg L w) (deg M w)))
  rw [h.left.total,h.cl,mul_comm]

end RHM.Family
