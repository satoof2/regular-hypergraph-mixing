import RHM.Parts.P23S2.Seats

namespace RHM.Parts.P23S3
open Finset P12S1 Seats P23S1 P23S2 MatrixBounds
noncomputable section
variable {n m d k : ℕ}
abbrev Tup (n m : ℕ) := Fin (4 * (m+1)) → Fin n
def pick (x : Tup n m) (i : Fin 4) := x (finProdFinEquiv (i,0))
def tailV (x : Tup n m) (i : Fin 4) (j : Fin m) := x (finProdFinEquiv (i,j.succ))
def rest (x : Tup n m) (i : Fin 4) := univ.image (tailV x i)
variable (z : SimpleArr n d k (m+1))
abbrev Orders := OrderedResidualCycle (m+1) (residual z)
def encode (t : Orders z) : Tup n m := fun a =>
  let b := finProdFinEquiv.symm a
  Fin.cases (label z (t.1 b.1)) (fun j => (t.2 b.1 j).val) b.2

@[simp] theorem pick_encode (t : Orders z) (i : Fin 4) :
    pick (encode z t) i = label z (t.1 i) := by simp [pick,encode]
@[simp] theorem tail_encode (t : Orders z) (i : Fin 4) (j : Fin m) :
    tailV (encode z t) i j = (t.2 i j).val := by unfold tailV encode; rw [Equiv.symm_apply_apply]; simp
@[simp] theorem rest_encode (t : Orders z) (i : Fin 4) :
    rest (encode z t) i = residual z (t.1 i) := by
  ext v
  simp only [rest,mem_image,mem_univ,true_and,tail_encode]
  constructor
  · rintro ⟨j,rfl⟩
    exact (t.2 i j).property
  · intro h
    exact ⟨(t.2 i).symm ⟨v,h⟩,by simp⟩

theorem encode_injective : Function.Injective (encode z) := by
  intro t u h
  apply orderedVertices_injective z
  funext a
  rcases a with ⟨i,_|j⟩
  · exact (pick_encode z t i).symm.trans ((congrArg (fun x => pick x i) h).trans (pick_encode z u i))
  · exact (tail_encode z t i j).symm.trans
      ((congrArg (fun x => tailV x i j) h).trans (tail_encode z u i j))

def edges := stateEdges (family z.val z.property)
def input (x : Tup n m) := ∏ i, ind (edges z) (rest x i) (pick x i)

theorem input_encode (t : Orders z) : input z (encode z t) = 1 := by
  apply prod_eq_one
  intro i _
  rw [rest_encode,pick_encode,ind,edges,if_pos ((labeled_seating z).input _)]

theorem encode_range (x : Tup n m) (h : input z x ≠ 0) : x ∈ Set.range (encode z) := by
  have one (i : Fin 4) : ∃ s : Seat k (m+1), label z s = pick x i ∧ residual z s = rest x i := by
    have hi : pick x i ∉ rest x i ∧ insert (pick x i) (rest x i) ∈ edges z := by
      by_contra hn
      apply h
      exact prod_eq_zero (mem_univ i) (by rw [ind,if_neg hn])
    obtain ⟨e,he,eq⟩ := mem_map.mp hi.2
    obtain ⟨b,rfl⟩ := mem_family_iff.mp he
    change blockVerts z.val b = insert (pick x i) (rest x i) at eq
    obtain ⟨j,hj⟩ := mem_blockVerts_iff.mp (show pick x i ∈ blockVerts z.val b by simp [eq])
    refine ⟨(b,j),hj,?_⟩
    change (blockVerts z.val b).erase (vertexAt z.val b j) = _
    rw [hj,eq,erase_insert hi.1]
  choose s hs hr using one
  have en (i : Fin 4) : ∃ e : Fin m ≃ residual z (s i), ∀ j, (e j).val = tailV x i j := by
    let f : Fin m → residual z (s i) := fun j =>
      ⟨tailV x i j, by rw [hr]; exact mem_image_of_mem _ (mem_univ j)⟩
    have sur : Function.Surjective f := by
      rintro ⟨v,hv⟩
      rw [hr] at hv
      obtain ⟨j,_,hj⟩ := mem_image.mp hv
      exact ⟨j,Subtype.ext hj⟩
    have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨sur,by simp [(labeled_seating z).card_Q]⟩
    exact ⟨Equiv.ofBijective f bij,fun _ => rfl⟩
  choose e he using en
  let t : Orders z := ⟨s,e⟩
  refine ⟨t,?_⟩
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  cases j using Fin.cases with
  | zero => exact (pick_encode z t i).trans (hs i)
  | succ j => exact (tail_encode z t i j).trans (he i j)


def weight (R : Finset (Fin n)) (x : Tup n m) : ℝ :=
  if Good R x then input z x / ((n-R.card).descFactorial (4*(m+1)) : ℝ) else 0

def cost (n r h : ℕ) (p E : ℝ) :=
  (p^4)⁻¹ * E + (((4*r).choose 2 + 4*r*h : ℕ) : ℝ) / ((n:ℝ)*p^4)

theorem trace_bound (R : Finset (Fin n)) {q N p E : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hN : N = n*q) (hp : p = (m.factorial : ℝ)*q/(n:ℝ)^m)
    (U : Matrix (Seat k (m+1)) (Seat k (m+1)) ℝ) (hu : ∀ i j, |U i j| ≤ 1)
    (f : Tup n m → ℝ) (hf : ∀ t, f (encode z t) = cycleValue U t.1)
    (hE : 0 ≤ E) (ha : |∑ x, weight z R x * f x| ≤ E) :
    |traceFour U / N^4| ≤ cost n (m+1) R.card p E := by
  let g := fun x => input z x * f x
  have off (x) (h : x ∉ Set.range (encode z)) : g x = 0 := by
    exact (congrArg (· * f x) (not_ne_iff.mp (mt (encode_range z x) h))).trans (zero_mul _)
  have on (t) : cycleValue U t.1 = g (encode z t) := by
    simp only [g,input_encode,one_mul,hf]
  rw [labeled_trace_eq_ordered_div z, Fintype.sum_of_injective _ (encode_injective z) _ g off on,
    div_div]
  apply interior_tuple_bound (m+1) n (by omega) hn R hq hN hp hE g
  · intro x
    by_cases hx : x ∈ Set.range (encode z)
    · obtain ⟨t,rfl⟩ := hx
      rw [← on]
      exact abs_cycleValue_le_one U hu _
    · rw [off x hx,abs_zero]; norm_num
  · let C := (n-R.card).descFactorial (4*(m+1))
    have heq : (∑ x, weight z R x * f x) =
        (∑ x ∈ univ.filter (Good R), g x) / (C:ℝ) := by
      rw [sum_div,sum_filter]
      exact sum_congr rfl fun x _ => by simp [weight,g,C,ite_mul,div_mul_eq_mul_div]
    rw [heq,abs_div,Nat.abs_cast] at ha
    by_cases hc : C = 0
    · have hem : (univ.filter (Good R) : Finset (Tup n m)) = ∅ :=
        card_eq_zero.mp ((card_good_fourR _ _ _).trans hc)
      rw [hem,sum_empty,abs_zero]
      exact mul_nonneg (by positivity) hE
    · exact (div_le_iff₀ (by positivity : 0 < (C:ℝ))).mp ha |>.trans_eq (mul_comm _ _)

def left (x : Tup n m) (i : Fin 4) := ind (edges z) (rest x i) (pick x (i+1))
def right (x : Tup n m) (i : Fin 4) := ind (edges z) (rest x (i+1)) (pick x i)
def test (R : Finset (Fin n)) (x : Tup n m) (i : Fin 4) :=
  ind2 (edges z) R (pick x i) (pick x (i+1))

def FError (p ε : ℝ) := ∀ a : Fin 4 → Fin 4,
  |(∑ x, weight z ∅ x * ∏ i, fChoiceMonomial (left z x i) (right z x i) (a i)) -
    p^4 * ∏ i, fChoiceMonomial p p (a i)| ≤ ε

def GError (R : Finset (Fin n)) (p ε : ℝ) := ∀ a : Fin 4 → Fin 2,
  |(∑ x, weight z R x * ∏ i, gChoiceMonomial (test z R x i) (a i)) -
    p^4 * ∏ i, gChoiceMonomial p (a i)| ≤ ε


variable {q N p ε : ℝ}
theorem trace_F (hn : 0 < n) (hq : 0 < q) (hN : N = n*q)
    (hp : p = (m.factorial : ℝ)*q/(n:ℝ)^m) (hp1 : p ≤ 1)
    (he : 0 ≤ ε) (h : FError z p ε) :
    |traceFour (Fmat (edges z) p (label z) (residual z)) / N^4| ≤
      cost n (m+1) 0 p (256*ε) := by
  have h0 : 0 ≤ p := by rw [hp]; positivity
  refine trace_bound z ∅ hn hq hN hp _ (abs_Fmat_le_one _ h0 hp1 _ _)
    (fun x => ∏ i, fFactor p (left z x i) (right z x i)) ?_ (by positivity)
    (f_weighted_average_bound h0 hp1 _ _ _ ε h)
  intro t
  simp only [Fin.prod_univ_four,left,right,rest_encode,pick_encode]
  rfl

theorem trace_G (R : Finset (Fin n)) (hn : 0 < n) (hq : 0 < q) (hN : N = n*q)
    (hp : p = (m.factorial : ℝ)*q/(n:ℝ)^m) (hp1 : p ≤ 1)
    (he : 0 ≤ ε) (h : GError z R p ε) :
    |traceFour (Gmat (edges z) p (label z) R) / N^4| ≤
      cost n (m+1) R.card p (16*ε) := by
  have h0 : 0 ≤ p := by rw [hp]; positivity
  refine trace_bound z R hn hq hN hp _ (abs_Gmat_le_one _ h0 hp1 _ _)
    (fun x => ∏ i, (test z R x i - p)) ?_ (by positivity)
    (g_weighted_average_bound h0 hp1 _ _ ε h)
  intro t
  simp only [Fin.prod_univ_four,test,pick_encode]
  rfl

theorem trace_G_max (hn : 0 < n) (hq : 0 < q) (hN : N = n*q)
    (hp : p = (m.factorial : ℝ)*q/(n:ℝ)^m) (hp1 : p ≤ 1)
    (he : 0 ≤ ε) (h : ∀ R : Finset (Fin n), R.card + 1 = m → GError z R p ε) :
    (⨆ R : {R : Finset (Fin n) // R.card + 1 = m},
      |traceFour (Gmat (edges z) p (label z) R.val) / N^4|) ≤
      cost n (m+1) (m-1) p (16*ε) := by
  apply Real.iSup_le
  · intro R
    have eq : R.val.card = m-1 := by have := R.property; omega
    exact (trace_G z R.val hn hq hN hp hp1 he (h _ R.property)).trans_eq (by rw [eq])
  · unfold cost
    positivity


section Patterns
variable {x : Tup n m} {R : Finset (Fin n)}

theorem pick_eq (h : Good R x) (i j : Fin 4) : pick x i = pick x j ↔ i = j := by
  simp only [pick,h.1.eq_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq,and_true]

theorem pick_not_rest (h : Good R x) (i j : Fin 4) : pick x i ∉ rest x j := by
  intro a
  obtain ⟨l,_,e⟩ := mem_image.mp a
  exact Fin.succ_ne_zero l (congrArg Prod.snd (finProdFinEquiv.injective (h.1 e)))

def cross (x : Tup n m) (ij : Fin 4 × Fin 4) :=
  insert (pick x ij.2) (rest x ij.1)
def rooted (R : Finset (Fin n)) (x : Tup n m) (i : Fin 4) :=
  insert (pick x i) (insert (pick x (i+1)) R)

theorem cross_injective (hm : 0 < m) (h : Good R x) : Function.Injective (cross x) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ e
  have v : pick x j ∈ cross x (a,b) := e ▸ mem_insert_self _ _
  have jb := (pick_eq h j b).mp ((mem_insert.mp v).resolve_right (pick_not_rest h j a))
  let l : Fin m := ⟨0,hm⟩
  have u : tailV x i l ∈ rest x i := mem_image_of_mem _ (mem_univ _)
  have w : tailV x i l ∈ cross x (a,b) := by rw [← e]; exact mem_insert_of_mem u
  have ne : tailV x i l ≠ pick x b := fun eq => pick_not_rest h b i (eq ▸ u)
  obtain ⟨t,_,et⟩ := mem_image.mp ((mem_insert.mp w).resolve_left ne)
  exact Prod.ext (congrArg Prod.fst (finProdFinEquiv.injective (h.1 et))).symm jb

/-- Inputs, forward crosses, reverse crosses. -/
def indices (a : Fin 4 × Fin 3) : Fin 4 × Fin 4 :=
  ![(a.1,a.1),(a.1,a.1+1),(a.1+1,a.1)] a.2

theorem F_distinct (hm : 0 < m) (h : Good R x) :
    Function.Injective (cross x ∘ indices) := by
  apply (cross_injective hm h).comp
  show ∀ ⦃a b : Fin 4 × Fin 3⦄, indices a = indices b → a = b
  decide

theorem rooted_injective (h : Good R x) : Function.Injective (rooted R x) := by
  have mem (i j : Fin 4) : pick x i ∈ rooted R x j ↔ i = j ∨ i = j+1 := by
    simp only [rooted,mem_insert,pick_eq h,show pick x i ∉ R from h.2 _,or_false]
  intro i j e
  have a := (mem i j).mp (e ▸ (show pick x i ∈ rooted R x i from mem_insert_self _ _))
  have b := (mem j i).mp (e.symm ▸ (show pick x j ∈ rooted R x j from mem_insert_self _ _))
  exact (by decide : ∀ i j : Fin 4, (i = j ∨ i = j+1) → (j = i ∨ j = i+1) → i = j) i j a b

theorem rooted_ne_cross (h : Good R x) (i : Fin 4) (a : Fin 4 × Fin 4) :
    rooted R x i ≠ cross x a := by
  intro e
  have both (j : Fin 4) (u : pick x j ∈ rooted R x i) : j = a.2 := by
    rw [e] at u
    exact (pick_eq h _ _).mp ((mem_insert.mp u).resolve_right (pick_not_rest h _ _))
  have eq := (both i (mem_insert_self _ _)).trans
    (both (i+1) (mem_insert_of_mem (mem_insert_self _ _))).symm
  exact (by decide : ∀ i : Fin 4, i ≠ i+1) i eq

theorem G_distinct (hm : 0 < m) (h : Good R x) :
    Function.Injective (Sum.elim (fun i => cross x (i,i)) (rooted R x)) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (congrArg Prod.fst (cross_injective hm h e))
  · exact (rooted_ne_cross h j _ e.symm).elim
  · exact (rooted_ne_cross h i _ e).elim
  · exact congrArg Sum.inr (rooted_injective h e)

theorem cross_card (h : Good R x) (a : Fin 4 × Fin 4) :
    (cross x a).card = m+1 := by
  have inj : Function.Injective (tailV x a.1) := by
    intro i j e
    exact Fin.succ_injective _ (congrArg Prod.snd (finProdFinEquiv.injective (h.1 e)))
  rw [cross,card_insert_of_not_mem (pick_not_rest h _ _),rest,card_image_of_injective _ inj,
    card_univ,Fintype.card_fin]

theorem rooted_card (h : Good R x) (hr : R.card+1=m) (i : Fin 4) :
    (rooted R x i).card = m+1 := by
  have hi : pick x i ∉ R := h.2 _
  have hj : pick x (i+1) ∉ R := h.2 _
  have ne := (pick_eq h i (i+1)).not.mpr ((by decide : ∀ i : Fin 4, i ≠ i+1) i)
  rw [rooted,card_insert_of_not_mem (by simp [hi,ne]),card_insert_of_not_mem hj,hr]
end Patterns


/-- Select exactly the factors in the corresponding term of the expansion. -/
def fMask (a : Fin 4 → Fin 4) : Finset (Fin 4 × Fin 3) :=
  univ.filter fun b => b.2 = 0 ∨ a b.1 = 3 ∨ (b.2 = 1 ∧ a b.1 = 1) ∨
    (b.2 = 2 ∧ a b.1 = 2)
def gMask (a : Fin 4 → Fin 2) : Finset (Fin 4 × Fin 2) :=
  univ.filter fun b => b.2 = 0 ∨ a b.1 = 1

theorem f_product (a : Fin 4 → Fin 4) (u : Fin 4 × Fin 3 → ℝ) :
    (∏ b ∈ fMask a, u b) =
    (∏ i, u (i,0)) * ∏ i, fChoiceMonomial (u (i,1)) (u (i,2)) (a i) := by
  rw [fMask,prod_filter,Fintype.prod_prod_type,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_three]
  generalize a i = j
  fin_cases j <;> simp +decide [fChoiceMonomial,mul_assoc]

theorem g_product (a : Fin 4 → Fin 2) (u : Fin 4 × Fin 2 → ℝ) :
    (∏ b ∈ gMask a, u b) =
    (∏ i, u (i,0)) * ∏ i, gChoiceMonomial (u (i,1)) (a i) := by
  rw [gMask,prod_filter,Fintype.prod_prod_type,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_two]
  generalize a i = j
  fin_cases j <;> norm_num [gChoiceMonomial]

def present (e : Finset (Fin n)) : ℝ := if e ∈ edges z then 1 else 0
def fEdge (x : Tup n m) (b : Fin 4 × Fin 3) := cross x (indices b)
def gEdge (R : Finset (Fin n)) (x : Tup n m) (b : Fin 4 × Fin 2) :=
  if b.2 = 0 then cross x (b.1,b.1) else rooted R x b.1

theorem gEdge_injective {R : Finset (Fin n)} {x : Tup n m} (hm : 0 < m) (h : Good R x) :
    Function.Injective (gEdge R x) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b
  · intro e
    have eq := cross_injective hm h (show cross x (i,i) = cross x (j,j) from e)
    have ij : i = j := congrArg Prod.fst eq
    exact Prod.ext ij rfl
  · exact fun e => (rooted_ne_cross h j (i,i) e.symm).elim
  · exact fun e => (rooted_ne_cross h i (j,j) e).elim
  · exact fun e => Prod.ext (rooted_injective h (show rooted R x i = rooted R x j from e)) rfl

def pattern {A : Type} (R : Finset (Fin n)) (e : Tup n m → A → Finset (Fin n))
    (B : Finset A) : ℝ :=
  (∑ x ∈ univ.filter (Good R), ∏ b ∈ B, present z (e x b)) /
    ((n-R.card).descFactorial (4*(m+1)) : ℝ)

theorem pattern_eq {A : Type} (R : Finset (Fin n)) (e : Tup n m → A → Finset (Fin n))
    (B : Finset A) (u : Tup n m → ℝ)
    (hu : ∀ x, Good R x → (∏ b ∈ B, present z (e x b)) = input z x * u x) :
    pattern z R e B = ∑ x, weight z R x * u x := by
  rw [pattern,sum_div,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Good R x
  · simp [weight,h,hu x h,div_mul_eq_mul_div]
  · simp [weight,h]

theorem present_cross {R : Finset (Fin n)} {x : Tup n m} (h : Good R x) (i j : Fin 4) :
    present z (cross x (i,j)) = ind (edges z) (rest x i) (pick x j) := by
  simp [present,cross,ind,pick_not_rest h]

theorem F_of_patterns (h : ∀ a, |pattern z ∅ fEdge (fMask a) - p^(fMask a).card| ≤ ε) :
    FError z p ε := by
  intro a
  have den := f_product a (fun _ => p)
  simp only [prod_const,card_univ,Fintype.card_fin] at den
  rw [← den,← pattern_eq z ∅ fEdge (fMask a)
    (fun x => ∏ i, fChoiceMonomial (left z x i) (right z x i) (a i))]
  · exact h a
  · intro x hx
    rw [f_product]
    simp [fEdge,indices,present_cross z hx,input,left,right]

theorem G_of_patterns (R : Finset (Fin n))
    (h : ∀ a, |pattern z R (gEdge R) (gMask a) - p^(gMask a).card| ≤ ε) :
    GError z R p ε := by
  intro a
  have den := g_product a (fun _ => p)
  simp only [prod_const,card_univ,Fintype.card_fin] at den
  rw [← den,← pattern_eq z R (gEdge R) (gMask a)
    (fun x => ∏ i, gChoiceMonomial (test z R x i) (a i))]
  · exact h a
  · intro x hx
    have ht (i : Fin 4) : present z (rooted R x i) = test z R x i := by
      have ne := (pick_eq hx i (i+1)).not.mpr ((by decide : ∀ i : Fin 4, i ≠ i+1) i)
      have nr (j : Fin 4) : pick x j ∉ R := hx.2 _
      simp [present,rooted,test,ind2,nr,ne]
    rw [g_product]
    simp [gEdge,ht,present_cross z hx,input]


abbrev Emb (m : ℕ) (R : Finset (Fin n)) :=
  Fin (4*(m+1)) ↪ {v : Fin n // v ∉ R}

theorem pattern_mean {A : Type} (R : Finset (Fin n))
    (e : Tup n m → A → Finset (Fin n)) (B : Finset A) :
    pattern z R e B = mean (fun u : Emb m R =>
      ∏ b ∈ B, present z (e (fun j => (u j).val) b)) := by
  classical
  unfold pattern mean
  congr 1
  · rw [sum_subtype _ (fun x => show x ∈ univ.filter (Good R) ↔ Good R x by simp)]
    exact Fintype.sum_equiv (goodEquiv R) _ _ (fun _ => rfl)
  · simp only [Emb,Fintype.card_embedding_eq,Fintype.card_subtype_compl,
      Fintype.card_coe,Fintype.card_fin]

theorem fEdge_free (b : Fin 4 × Fin 3) :
    ∃ j, ∀ x : Tup n m, x j ∈ fEdge x b :=
  ⟨finProdFinEquiv ((indices b).2,0),fun _ => mem_insert_self _ _⟩

theorem gEdge_free (R : Finset (Fin n)) (b : Fin 4 × Fin 2) :
    ∃ j, ∀ x : Tup n m, x j ∈ gEdge R x b := by
  refine ⟨finProdFinEquiv (b.1,0),fun x => ?_⟩
  unfold gEdge
  split <;> exact mem_insert_self _ _

theorem gEdge_card {R : Finset (Fin n)} {x : Tup n m} (h : Good R x)
    (hr : R.card+1=m) (b : Fin 4 × Fin 2) : (gEdge R x b).card = m+1 := by
  unfold gEdge
  split
  · exact cross_card h _
  · exact rooted_card h hr _

/-- Direct input for normBound_of_traceFour_le. Both errors are statewise. -/
theorem interior_traces {δ : ℝ} (hn : 0 < n) (hq : 0 < q) (hN : N = n*q)
    (hp : p = (m.factorial : ℝ)*q/(n:ℝ)^m) (hp1 : p ≤ 1)
    (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hf : ∀ a, |pattern z ∅ fEdge (fMask a) - p^(fMask a).card| ≤ ε)
    (hg : ∀ R : Finset (Fin n), R.card+1=m → ∀ a,
      |pattern z R (gEdge R) (gMask a) - p^(gMask a).card| ≤ δ) :
    traceFour (Fmat (edges z) p (label z) (residual z)) ≤
      cost n (m+1) 0 p (256*ε) * N^4 ∧
    ∀ R : {R : Finset (Fin n) // R.card+1=m},
      traceFour (Gmat (edges z) p (label z) R.val) ≤
        cost n (m+1) (m-1) p (16*δ) * N^4 := by
  have pos : 0 < N^4 := by rw [hN]; positivity
  constructor
  · exact (div_le_iff₀ pos).mp ((le_abs_self _).trans
      (trace_F z hn hq hN hp hp1 he (F_of_patterns z hf)))
  · intro R
    have h := trace_G z R.val hn hq hN hp hp1 hd (G_of_patterns z _ (hg _ R.property))
    rw [show R.val.card = m-1 by have := R.property; omega] at h
    exact (div_le_iff₀ pos).mp ((le_abs_self _).trans h)

end
end RHM.Parts.P23S3
