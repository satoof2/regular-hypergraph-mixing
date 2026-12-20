import RHM.LowerDegrees
import RHM.Parts.P21S2

/-! Rooted patterns with a fixed injection space for all subpatterns. -/
namespace RHM.Patterns
open Finset Filter Parts P19S1 P21S2 LowerDegrees Observables P12S1 Codegree Classical
noncomputable section
variable {n r h f : ℕ}

abbrev Roots (n h : ℕ) := Fin h ↪ Fin n
abbrev Draw (n h f : ℕ) := Fin f ↪ Fin (n-h)
abbrev Slot (r h f : ℕ) := {e : Finset (Fin h ⊕ Fin f) // e.card = r}

/-- The labelling is onto the complement, so averaging all draws does not
introduce a multiplicity depending on the particular roots. -/
def outside (a : Roots n h) : Fin (n-h) ≃ ↥((univ.image a)ᶜ : Finset (Fin n)) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,card_compl,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin,Fintype.card_fin])

def label (a : Roots n h) : Fin (n-h) ↪ Fin n :=
  (outside a).toEmbedding.trans (Function.Embedding.subtype _)

lemma avoids (a : Roots n h) (i : Fin h) (j : Fin (n-h)) : a i ≠ label a j := by
  intro he
  exact (mem_compl.mp (outside a j).property) (mem_image.mpr ⟨i,mem_univ _,he⟩)

def assign (a : Roots n h) (u : Draw n h f) : (Fin h ⊕ Fin f) ↪ Fin n where
  toFun := Sum.elim a (fun j => label a (u j))
  inj' := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (a.injective eq)
    · exact (avoids a i (u j) eq).elim
    · exact (avoids a j (u i) eq.symm).elim
    · exact congrArg Sum.inr (u.injective ((label a).injective eq))

def realize {r' : ℕ} (hr : r = r') (a : Roots n h) (u : Draw n h f)
    (e : Slot r h f) : Edge n r' :=
  ⟨e.val.map (assign a u), by rw [card_map,e.property,hr]⟩

lemma simple {r' : ℕ} (hr : r = r') (a : Roots n h) (u : Draw n h f) :
    Function.Injective (realize hr a u) := by
  intro e g he
  exact Subtype.ext (Finset.map_injective (assign a u) (congrArg Subtype.val he))

structure Pattern (r h f : ℕ) where
  present : Finset (Slot r h f)
  absent : Finset (Slot r h f)
  disjoint : Disjoint present absent
  free : ∀ e ∈ present ∪ absent, ∃ j, Sum.inr j ∈ e.val

def Pattern.edges (P : Pattern r h f) := P.present ∪ P.absent

lemma free_slot (P : Pattern r h f) {r' : ℕ} (hr : r = r') (a : Roots n h)
    (e : Slot r h f) (he : e ∈ P.edges) :
    ∃ j : Fin f, ∀ u : Draw n h f, label a (u j) ∈ (realize hr a u e).val := by
  obtain ⟨j,hj⟩ := P.free e he
  exact ⟨j,fun u => mem_map.mpr ⟨Sum.inr j,hj,rfl⟩⟩

variable (s : Parameters)
def test (P : Pattern r h f) (hr : r = s.r) (x : X s) (a : Roots s.n h) :=
  mean fun u : Draw s.n h f =>
    (∏ e ∈ P.present, ind (realize hr a u e) x) *
      ∏ e ∈ P.absent, (1 - ind (realize hr a u e) x)

def predict (P : Pattern r h f) := s.p ^ P.present.card * (1-s.p) ^ P.absent.card

def error (P : Pattern r h f) (x : X s) :=
  if ht : r = s.r ∧ h ≤ s.n then
    letI : Nonempty (Roots s.n h) := ⟨⟨Fin.castLE ht.2,
      fun _ _ eq => Fin.ext (congrArg (fun j : Fin s.n => j.val) eq)⟩⟩
    univ.sup' univ_nonempty (fun a => |test s P ht.1 x a - predict s P|)
  else 0

lemma error_nonneg (P : Pattern r h f) (x : X s) : 0 ≤ error s P x := by
  unfold error
  split
  · rename_i ht
    letI : Nonempty (Roots s.n h) := ⟨⟨Fin.castLE ht.2,
      fun _ _ eq => Fin.ext (congrArg (fun j : Fin s.n => j.val) eq)⟩⟩
    exact (abs_nonneg _).trans (le_sup' (fun a => |test s P ht.1 x a - predict s P|) (mem_univ (Classical.arbitrary (Roots s.n h))))
  exact le_rfl

lemma test_le (P : Pattern r h f) (hr : r = s.r) (x : X s) (a : Roots s.n h) :
    |test s P hr x a - predict s P| ≤ error s P x := by
  have ha : h ≤ s.n := by simpa using Fintype.card_le_of_embedding a
  rw [error,dif_pos ⟨hr,ha⟩]
  exact le_sup' (fun b => |test s P hr x b - predict s P|) (mem_univ a)

def xi (x : X s) :=
  if hn : 0 < s.n then
    letI : NeZero s.n := ⟨hn.ne'⟩
    univ.sup' univ_nonempty (fun t : Fin s.n × Fin s.n =>
      if t.1 = t.2 then 0 else |w s x t.1 t.2 - (1-s.p)|)
  else 0

lemma xi_nonneg (x : X s) : 0 ≤ xi s x := by
  unfold xi
  split
  · rename_i hn
    let i : Fin s.n := ⟨0,hn⟩
    simpa using (le_sup' (fun t : Fin s.n × Fin s.n =>
      if t.1 = t.2 then 0 else |w s x t.1 t.2 - (1-s.p)|) (mem_univ (i,i)))
  exact le_rfl

lemma xi_le (x : X s) (i j : Fin s.n) (hij : i ≠ j) :
    |w s x i j - (1-s.p)| ≤ xi s x := by
  rw [xi,dif_pos (Nat.zero_lt_of_lt i.isLt)]
  simpa only [if_neg hij] using (le_sup' (fun t : Fin s.n × Fin s.n =>
    if t.1 = t.2 then 0 else |w s x t.1 t.2 - (1-s.p)|) (mem_univ (i,j)))

lemma code_le (hn : 0 < s.n) (x : X s) (I : Finset (Fin s.n)) (hi : I.card = s.r-1) :
    |C (s.r-1) I x - s.p| ≤ R s (s.r-1) x := by
  let e := I.equivFinOfCardEq hi
  let p := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : univ.image p = I := by
    ext i
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (e.symm j).property
    · intro h
      exact mem_image.mpr ⟨e ⟨i,h⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨i,h⟩)⟩
  exact eq ▸ deviation_le s hn x p p.injective

def edgeErr (x : X s) :=
  s.r * (xi s x + (R s (s.r-1) x + ((s.r-1:ℕ):ℝ)/s.n))

lemma edgeErr_nonneg (x : X s) : 0 ≤ edgeErr s x :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (xi_nonneg _ _)
    (add_nonneg (Rpos _ _ _) (by positivity)))

structure Ready (s : Parameters) : Prop where
  hd : s.d = s.q
  hq : 0 < s.q
  hr : 2 ≤ s.r
  hs : s.r ≤ s.n
  hA : 0 < s.A
  hp : s.p ≤ 1/2

lemma Ready.pos (u : Ready s) : 0 < s.n := by have := u.hr; have := u.hs; omega

theorem edge_action (u : Ready s) {k : ℕ} (z : ArrS s k) (e : Edge s.n s.r) :
    |Seats.L (ind e) z / ((s.n:ℝ)*s.d) -
      s.r*(1-s.p)*(ind e (family z.1 z.2) - s.p)| ≤ edgeErr s (family z.1 z.2) := by
  rw [show (s.n:ℝ)*s.d = s.N by simp [Parameters.N,u.hd]]
  exact single_edge s z e u.hr u.hs u.hA (by unfold Parameters.p; positivity)
    (u.hp.trans (by norm_num)) _ _ (xi_nonneg _ _) (xi_le _ _) (code_le s (u.pos s) _)

variable {W : (X s → ℝ) → ℝ} {K D : ℝ}

lemma edgeErr_mean (hw : Admissible s W K D) :
    W (edgeErr s) = s.r * (W (xi s) + (W (R s (s.r-1)) + ((s.r-1:ℕ):ℝ)/s.n)) := by
  obtain ⟨B,inst,μ,v,g,_,hp,eq⟩ := represent s hw
  rw [eq,eq,eq]
  let F := fun i => xi s (g i) + (R s (s.r-1) (g i) + ((s.r-1:ℕ):ℝ)/s.n)
  have a := P19S2.wavg_affine μ v F s.r 0 hp
  simp only [add_zero] at a
  unfold edgeErr
  rw [a]
  have b := P19S2.wavg_affine μ v (fun i => R s (s.r-1) (g i)) 1 (((s.r-1:ℕ):ℝ)/s.n) hp
  simp only [one_mul] at b
  rw [← b]
  simp only [wavg,F,mul_add,sum_add_distrib,add_div]

lemma W_sum_le (hw : Admissible s W K D) {B : Type} (I : Finset B)
    (F : X s → ℝ) (G : B → X s → ℝ) (h : ∀ x, F x ≤ ∑ i ∈ I, G i x) :
    W F ≤ ∑ i ∈ I, W (G i) := by
  obtain ⟨T,inst,μ,v,g,hu,hp,eq⟩ := represent s hw
  rw [eq]
  refine (wavg_mono μ v _ (fun i => ∑ j ∈ I, G j (g i)) hu hp (fun i => h _)).trans ?_
  rw [wavg_sum μ v I (fun j i => G j (g i))]
  exact sum_le_sum fun j _ => (eq (G j)).symm.le

def emb {r h f : ℕ} (hr : r = s.r) (a : Roots s.n h) (u : Draw s.n h f) :=
  realize hr a u

lemma expand (P : Pattern r h f) (hr : r = s.r) (x : X s) (a : Roots s.n h) :
    test s P hr x a = ∑ S ∈ P.absent.powerset, (-1:ℝ)^S.card *
      density (emb s hr) (P.present ∪ S) x a := by
  unfold test
  simp_rw [P21S1.prod_present_absent P.disjoint]
  unfold density mean indicatorProduct emb
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum,mul_div_assoc]

lemma inclusion [Nonempty (Roots s.n h)] (P : Pattern r h f) (hr : r = s.r)
    (hh : h ≤ s.n) (hw : Admissible s W K D) :
    W (error s P) ≤ ∑ S ∈ P.absent.powerset,
      W (devMax (density (emb s hr)) s.p (P.present ∪ S)) := by
  refine W_sum_le s hw _ _ _ fun x => ?_
  rw [error,dif_pos ⟨hr,hh⟩]
  refine sup'_le _ _ fun a _ => ?_
  rw [expand]
  exact (P21S1.abs_alt_sum_sub_pred_le P.disjoint
    (fun G => density (emb s hr) G x a) s.p).trans
      (sum_le_sum fun S _ => le_devMax _ _ _ x a)

def allowance (m roots : ℕ) (K D : ℝ) (W : (X s → ℝ) → ℝ) :=
  estimate s.n s.r m roots (Real.sqrt s.n) K D (W (edgeErr s)) / (s.r*(1-s.p))

theorem present_bound [Nonempty (Roots s.n h)] [Nonempty (Draw s.n h f)]
    (P : Pattern r h f) (hr : r = s.r) (large : 2*h ≤ s.n)
    (u : Ready s) (hw : Admissible s W K D) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (J : Finset (Slot r h f)) (hJ : J ⊆ P.edges) :
    W (devMax (density (emb s hr)) s.p J) ≤
      J.card * allowance s P.edges.card (Fintype.card (Roots s.n h)) K D W := by
  obtain ⟨k,H,inst,v,B,sub,rev,del,hm,en,eq⟩ := hw
  have hn := u.pos s
  have hd : 0 < s.d := u.hd.symm ▸ u.hq
  have N : (s.N:ℝ) = (s.n:ℝ)*s.d := by simp [Parameters.N,u.hd]
  rw [N] at del en
  unfold allowance
  rw [eq,eq,← mul_div_assoc]
  exact injective_bound (emb s hr) P.edges u.hr hn hd label
    (by rw [Fintype.card_fin]; omega) (free_slot P hr)
    (fun a w => (simple hr a w).injOn) s.p (Real.sqrt s.n) K D
    (by unfold Parameters.p; positivity) u.hp (by positivity) hK hD v B sub rev del hm en
    (lift s k (edgeErr s)) (fun z => edgeErr_nonneg _ _) (fun z _ _ _ _ => edge_action s u z _) J hJ

def Pattern.factor (P : Pattern r h f) : ℕ :=
  ∑ S ∈ P.absent.powerset, (P.present ∪ S).card

/-- A single bound for required and forbidden edges on the same free draws. -/
theorem pattern_bound (P : Pattern r h f) (hr : r = s.r)
    (large : 2*h ≤ s.n) (room : h+f ≤ s.n)
    (u : Ready s) (hw : Admissible s W K D) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    W (error s P) ≤ P.factor * allowance s P.edges.card (Fintype.card (Roots s.n h)) K D W := by
  letI : Nonempty (Roots s.n h) := ⟨⟨Fin.castLE (by omega),
    fun _ _ eq => Fin.ext (congrArg (fun j : Fin s.n => j.val) eq)⟩⟩
  letI : Nonempty (Draw s.n h f) := ⟨⟨Fin.castLE (by omega),
    fun _ _ eq => Fin.ext (congrArg (fun j : Fin (s.n-h) => j.val) eq)⟩⟩
  refine (inclusion s P hr (by omega) hw).trans ?_
  unfold Pattern.factor
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun S hs => present_bound s P hr large u hw hK hD _ ?_
  exact union_subset_union (Subset.refl _) (mem_powerset.mp hs)

section Sequence
variable (r : ℕ) (P : ℕ → Parameters)
  (L : ∀ n, (X (P n) → ℝ) → ℝ) (K D η : ℝ)

def Interior : Prop :=
  ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
    0 < (P n).q ∧ 0 < (P n).A ∧ η ≤ (P n).p ∧ (P n).p ≤ 1/2

lemma eventually_ready (hr : 2 ≤ r) (hu : Interior r P η) :
    ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ Ready (P n) := by
  filter_upwards [hu,eventually_ge_atTop r] with n u hn
  obtain ⟨en,er,hd,hq,hA,_,hp⟩ := u
  exact ⟨en,er,hd,hq,by rw [er]; exact hr,by rw [er,en]; exact hn,hA,hp⟩

theorem edgeErr_zero (hr : 2 ≤ r) (hη : 0 < η) (hu : Interior r P η)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (L n) K D)
    (h20 : Tendsto (fun n => L n (xi (P n))) atTop (nhds 0)) :
    Tendsto (fun n => L n (edgeErr (P n))) atTop (nhds 0) := by
  have h19 := LowerDegrees.interior r hr P L K D η hη hu hw (r-1) (by omega) le_rfl
  have t : Tendsto (fun n : ℕ => ((r-1:ℕ):ℝ)/n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := (h20.add (h19.add t)).const_mul (r:ℝ)
  rw [add_zero,add_zero,mul_zero] at a
  apply a.congr'
  filter_upwards [hu,hw] with n u v
  rw [edgeErr_mean _ v,u.1,u.2.1]

lemma roots_poly (h : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ Fintype.card (Roots n h) ∧
      (Fintype.card (Roots n h):ℝ) ≤ 1*(n:ℝ)^(h:ℝ) := by
  filter_upwards [eventually_ge_atTop h] with n hn
  letI : Nonempty (Roots n h) := ⟨⟨Fin.castLE hn,
    fun _ _ eq => Fin.ext (congrArg (fun j : Fin n => j.val) eq)⟩⟩
  refine ⟨Fintype.card_pos,?_⟩
  rw [one_mul,Real.rpow_natCast]
  have t : Fintype.card (Roots n h) ≤ n^h := by
    simpa [Roots,Fintype.card_embedding_eq] using Nat.descFactorial_le_pow n h
  exact_mod_cast t

/-- Equation (pattern), with absent edges and a state-dependent choice of roots. -/
theorem pattern_limit (G : Pattern r h f) (hr : 2 ≤ r) (hη : 0 < η)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hu : Interior r P η)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (L n) K D)
    (h20 : Tendsto (fun n => L n (xi (P n))) atTop (nhds 0)) :
    Tendsto (fun n => L n (error (P n) G)) atTop (nhds 0) := by
  refine injective_limit r G.edges.card G.factor hr K D
    (fun n => Fintype.card (Roots n h)) (fun n => L n (edgeErr (P n))) (fun n => (P n).p)
    _ 1 h one_pos hK hD (roots_poly h) ?_ (edgeErr_zero r P L K D η hr hη hu hw h20) ?_ ?_
  · exact hw.mono fun _ u => Wpos _ u (edgeErr_nonneg _)
  · filter_upwards [eventually_ready r P η hr hu] with n u
    exact u.2.2.hp
  filter_upwards [eventually_ready r P η hr hu,hw,eventually_ge_atTop (2*h),
    eventually_ge_atTop (h+f)] with n u v hn ht
  obtain ⟨en,er,z⟩ := u
  have a := pattern_bound (P n) G er.symm (by rw [en]; exact hn)
    (by rw [en]; exact ht) z v hK hD
  unfold allowance at a
  rw [en,er,← mul_div_assoc] at a
  exact ⟨Wpos _ v (error_nonneg _ _),a⟩
end Sequence

/-- Different intersection types may have different numbers of roots and free slots. -/
structure Case (r : ℕ) where
  roots : ℕ
  free : ℕ
  pattern : Pattern r roots free

variable {I : Type} [Fintype I] [Nonempty I]

def worst (G : I → Case r) (x : X s) :=
  univ.sup' univ_nonempty (fun i => error s (G i).pattern x)

lemma worst_nonneg (G : I → Case r) (x : X s) : 0 ≤ worst s G x :=
  (error_nonneg s (G (Classical.arbitrary I)).pattern x).trans
    (le_sup' (fun i => error s (G i).pattern x) (mem_univ _))

theorem selected_le (G : I → Case r) (hr : r = s.r) (x : X s) (i : I)
    (a : Roots s.n (G i).roots) :
    |test s (G i).pattern hr x a - predict s (G i).pattern| ≤ worst s G x :=
  (test_le s _ hr x a).trans (le_sup' (fun j => error s (G j).pattern x) (mem_univ i))

theorem union_le (G : I → Case r) (hw : Admissible s W K D) :
    W (worst s G) ≤ ∑ i, W (error s (G i).pattern) := by
  refine W_sum_le s hw univ _ (fun i => error s (G i).pattern) fun x => ?_
  exact sup'_le _ _ fun i hi => single_le_sum
    (fun j _ => error_nonneg s (G j).pattern x) hi

theorem union_bound (G : I → Case r) (hr : r = s.r)
    (large : ∀ i, 2*(G i).roots ≤ s.n) (room : ∀ i, (G i).roots + (G i).free ≤ s.n)
    (u : Ready s) (hw : Admissible s W K D) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    W (worst s G) ≤ ∑ i, (G i).pattern.factor *
      allowance s (G i).pattern.edges.card (Fintype.card (Roots s.n (G i).roots)) K D W :=
  (union_le s G hw).trans (sum_le_sum fun i _ =>
    pattern_bound s _ hr (large i) (room i) u hw hK hD)

theorem union_limit (G : I → Case r) (hr : 2 ≤ r)
    (P : ℕ → Parameters) (L : ∀ n, (X (P n) → ℝ) → ℝ)
    (K D η : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (hD : 0 ≤ D) (hu : Interior r P η)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (L n) K D)
    (h20 : Tendsto (fun n => L n (xi (P n))) atTop (nhds 0)) :
    Tendsto (fun n => L n (worst (P n) G)) atTop (nhds 0) := by
  have t := tendsto_finset_sum (univ : Finset I) (fun i _ =>
    pattern_limit r P L K D η (G i).pattern hr hη hK hD hu hw h20)
  simp only [sum_const_zero] at t
  exact squeeze_zero' (hw.mono fun n v => Wpos _ v (worst_nonneg _ G))
    (hw.mono fun n v => union_le _ G v) t

end
end RHM.Patterns
