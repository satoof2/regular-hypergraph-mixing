import RHM.Parts.P19S1

namespace RHM.LowerDegrees
open Finset Parts P19S1 P19S2 P20S2 P18S2 Codegree Seats P12S1 P12S2 Observables
open Filter Classical
noncomputable section
export RHM.Parts.P19S1 (sparse rank_two psi_admissible star_admissible uniform_admissible)
variable (s : Parameters) {a m l k : ℕ}
local notation "A" => Fin s.n
local notation "Z" => ArrS s k

def U (l : ℕ) := centered (n := s.n) (r := s.r) (d := s.d) l s.p
def V (l m : ℕ) (x : X s) (p : Fin a → A) := moment (sample (U s l) m) x p
def R (l : ℕ) (x : X s) :=
  if hn : 0 < s.n then
    letI : NeZero s.n := ⟨hn.ne'⟩
    rootMax (fun y (p : Fin l → A) => |U s l y (roots p)|) x
  else 0
def peak (l a : ℕ) (x : X s) :=
  if hn : 0 < s.n then
    letI : NeZero s.n := ⟨hn.ne'⟩
    rootMax (V s (a := a) l (l-a)) x
  else 0

lemma unit (h : Regime s) (x : X s) (S : Multiset A) : |U s l x S| ≤ 1 :=
  centered_unit x S l (by unfold Parameters.p; positivity) (h.density.trans (by norm_num))

lemma U_eq (x : X s) (S : Multiset A) (hs : S.toFinset.card = l) :
    U s l x S = C l S.toFinset x - s.p := by
  simp [U,centered,hs,C,Y,div_mul_eq_mul_div]

def row (l : ℕ) (x : X s) (S : Multiset A) (i : A) :=
  mean fun j => w s x i j * U s l x S *
    (U s l x S - U s l x ({j} + S.erase i))

lemma row_le (h : Regime s) (x : X s) (S : Multiset A) (hs : S.toFinset.card = l)
    (hd : S.Nodup) (i : A) (hi : i ∈ S.toFinset) :
    row s l x S i ≤ U s l x S *
      ((∑ j ∈ univ \ S.toFinset, w s x i j *
        (C l S.toFinset x - C l (insert j (S.toFinset.erase i)) x)) / s.n) +
      2*l/s.n := by
  let F := fun j => w s x i j * U s l x S *
    (U s l x S - U s l x ({j} + S.erase i))
  have e : (S.erase i).toFinset = S.toFinset.erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hd.not_mem_erase]
    simp [Multiset.mem_erase_of_ne hj,hj]
  have he : (∑ j ∈ univ \ S.toFinset, F j) = U s l x S *
      ∑ j ∈ univ \ S.toFinset, w s x i j *
        (C l S.toFinset x - C l (insert j (S.toFinset.erase i)) x) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have t : j ∉ S.toFinset.erase i := fun u => (mem_sdiff.mp hj).2 (mem_of_mem_erase u)
    have eq : ({j} + S.erase i : Multiset A).toFinset = insert j (S.toFinset.erase i) := by
      rw [← e,Multiset.singleton_add,Multiset.toFinset_cons]
    have hc : ({j} + S.erase i : Multiset A).toFinset.card = l := by
      rw [eq,card_insert_of_not_mem t,card_erase_add_one hi,hs]
    unfold F
    rw [U_eq s x _ hs,U_eq s x _ hc,eq]
    ring
  have ub : ∑ j ∈ S.toFinset, F j ≤ 2*l := by
    have u (j : A) : F j ≤ 2 := by
      refine (le_abs_self _).trans ?_
      unfold F
      rw [abs_mul,abs_mul,abs_of_nonneg (by unfold w; positivity : 0 ≤ w s x i j)]
      have t := (abs_sub _ _).trans (add_le_add (unit s (l:=l) h x S)
        (unit s (l:=l) h x ({j} + S.erase i)))
      exact (mul_le_mul (mul_le_mul (unit_weight s x h.small i j) (unit s h x S)
        (abs_nonneg _) zero_le_one) t (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simpa [hs,mul_comm] using sum_le_sum (s := S.toFinset) (fun j _ => u j)
  change mean F ≤ _
  rw [mean,Fintype.card_fin,← sum_sdiff (subset_univ S.toFinset),he,add_div,mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right ub (Nat.cast_nonneg _))

def alpha (r l : ℕ) : ℝ := 4 * ((r-l).factorial:ℝ)
def err (r l : ℕ) : ℝ := 4 * (l:ℝ)^2 + alpha r l * (2*r)

lemma grad_U (S : Multiset A) (z : Z) (t : Sym2 (Seat k s.r))
    (hs : S.toFinset.card = l) :
    gradient (fun x => U s l x S) t z = gradient (C l S.toFinset) t z := by
  simp only [gradient,grad,U_eq s _ S hs,sub_sub_sub_cancel_right]

lemma changes (h : Regime s) (hl : l < s.r) (S : Multiset A) (z : Z) :
    (∀ t, |gradient (fun x => U s l x S) t z| ≤ alpha s.r l / s.n) ∧
    (∑ t, |gradient (fun x => U s l x S) t z|) ≤ 2*(s.r:ℝ)*s.N := by
  by_cases hs : S.toFinset.card = l
  · simp_rw [grad_U s S z _ hs]
    refine ⟨code_step _ z hl (n_pos s h),?_⟩
    simpa only [Parameters.N,Nat.cast_mul,h.small] using code_total _ z hs (n_pos s h)
  have e (t : Sym2 (Seat k s.r)) : gradient (fun x => U s l x S) t z = 0 := by
    simp [gradient,grad,U,centered,hs]
  simp only [e,abs_zero,sum_const_zero]
  constructor
  · intro; unfold alpha; positivity
  · positivity

lemma rows (h : Regime s) (x : X s) (p : Fin a → A) (v : Fin m → A)
    (hl : a+m = l) :
    let S := roots p + roots v
    (∑ i, row s l x S (v i)) + (∑ i, row s l x S (p i)) ≤
      U s l x S * scaledLaplacian s.A s.N (paperKernel s) (C l S.toFinset) x +
      l * (2*l/(s.n:ℝ)) := by
  intro S
  by_cases hs : S.toFinset.card = l
  · have hd : S.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by
      rw [hs]; simp [S,roots,Multiset.card_sum,hl])
    let f : Fin m ⊕ Fin a → A := Sum.elim v p
    have eq : univ.image f = S.toFinset := by
      ext i
      simp [S,roots_toFinset,← Multiset.mem_toFinset,f,Sum.exists,or_comm]
    have hf : Set.InjOn f (univ : Finset (Fin m ⊕ Fin a)) := by
      rw [← card_image_iff,eq,hs,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      omega
    have t := sum_le_sum (s := S.toFinset) fun i hi => row_le s h x S hs hd i hi
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs,← codegree_drift s h.scale] at t
    have u : ∑ i ∈ S.toFinset, row s l x S i = (∑ i, row s l x S (v i)) +
        ∑ i, row s l x S (p i) := by rw [← eq,sum_image hf,Fintype.sum_sum_type]; rfl
    rw [u] at t
    exact t
  have hz : U s l x S = 0 := by simp [U,centered,hs]
  simp only [row,hz,mul_zero,zero_mul,mean,sum_const_zero,zero_div,add_zero,zero_add]
  positivity

lemma point (h : Regime s) (hl : l < s.r) (z : Z) (p : Fin a → A) (v : Fin m → A)
    (ha : a+m = l) :
    let S := roots p + roots v
    let x := family z.1 z.2
    2 * ((∑ i, row s l x S (v i)) + (∑ i, row s l x S (p i))) - err s.r l / s.n ≤
      L (fun y => U s l y S ^ 2) z / s.N := by
  intro S x
  let F := fun y => U s l y S
  have hn := n_pos s h
  have hN := N_pos s h
  have hd : 0 ≤ alpha s.r l / s.n := by unfold alpha; positivity
  have t := changes s h hl S z
  have sq : (∑ t, gradient F t z ^ 2) / s.N ≤ alpha s.r l / s.n * (2*s.r) := by
    rw [div_le_iff₀ hN,mul_assoc]
    simpa only [one_mul] using Drift.square_sum_le_variation univ (fun _ => 1)
      (fun t => gradient F t z) _ (2*(s.r:ℝ)*s.N) hd (fun _ _ => zero_le_one)
      (fun i _ => t.1 i) (by simpa only [one_mul] using t.2)
  have eq : U s l x S * (L F z / s.N) =
      U s l x S * scaledLaplacian s.A s.N (paperKernel s) (C l S.toFinset) x := by
    by_cases hs : S.toFinset.card = l
    · unfold F L
      simp_rw [grad_U s S z _ hs]
      rw [← normalized_seat_laplacian s h.scale _ z]
      rfl
    simp [U,centered,hs]
  have u := rows s h x p v ha
  change _ ≤ L (fun y => F y ^ 2) z / s.N
  rw [square,sub_div,mul_div_assoc, mul_assoc]
  change _ ≤ 2 * (U s l x S * (L F z / s.N)) - _
  rw [eq]
  unfold err
  dsimp only at u
  unfold x S at *
  simp only [div_eq_mul_inv] at *
  linarith only [u,sq]

lemma mean_sum {B D : Type} [Fintype B] [Fintype D] (f : B → D → ℝ) :
    mean (fun u => ∑ i, f u i) = ∑ i, mean (fun u => f u i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

lemma grad_mean {B : Type} [Fintype B] (f : X s → B → ℝ) (z : Z) (t : Sym2 (Seat k s.r)) :
    gradient (fun x => mean (f x)) t z = mean (fun i => gradient (fun x => f x i) t z) := by
  by_cases ht : Active t z
  · simp only [gradient,grad,ht,if_true,mean_sub]
  simp [gradient,grad,ht,mean]

def free (l : ℕ) (x : X s) (p : Fin a → A) (i : Fin m) :=
  mean fun v : Fin m → A => row s l x (roots p + roots v) (v i)

def fixed (l m : ℕ) (x : X s) (p : Fin a → A) (i : Fin a) :=
  mean fun v : Fin m → A => row s l x (roots p + roots v) (p i)

lemma averaged [NeZero s.n] (h : Regime s) (hl : l < s.r) (z : Z) (p : Fin a → A)
    (ha : a+m = l) :
    let x := family z.1 z.2
    2 * ((∑ i : Fin m, free s l x p i) + ∑ i, fixed s l m x p i) - err s.r l / s.n ≤
      L (fun y => V s l m y p) z / s.N := by
  have H := mean_le_mean (fun v : Fin m → A => point s h hl z p v ha)
  rw [mean_sub,mean_const_mul,mean_const,mean_add,mean_sum,mean_sum] at H
  refine H.trans (le_of_eq ?_)
  let F := fun y (v : Fin m → A) => U s l y (roots p + roots v) ^ 2
  change mean (fun v => (∑ t, gradient (fun y => F y v) t z) / (s.N:ℝ)) =
    (∑ t, gradient (fun y => mean (F y)) t z) / (s.N:ℝ)
  simp_rw [grad_mean s F z]
  unfold mean
  rw [← sum_div,← sum_div,sum_comm,div_div,div_div,mul_comm]

lemma free_eq (x : X s) (p : Fin a → A) (i : Fin (m+1)) :
    free s l x p i = sliceEnergy (w s x)
      (fun v : Fin (m+1) → A => U s l x (roots p + roots v)) i := by
  unfold free sliceEnergy
  rw [← mean_slice _ i]
  congr 1
  funext v
  dsimp only [RHM.inner]
  congr 1
  funext y
  have eq (j : A) : roots (i.insertNth (α := fun _ => A) j v) = {j} + roots v := by
    unfold roots
    rw [Fin.sum_univ_succAbove _ i]
    simp
  simp only [row,eq,Fin.insertNth_apply_same,vertexOp,mean,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [add_left_comm (roots p) ({y} : Multiset A),Multiset.singleton_add,
    Multiset.erase_cons_head,add_left_comm (roots p) ({j} : Multiset A)]
  simp only [Multiset.singleton_add]
  ring

lemma fixed_eq (x : X s) (p : Fin (a+1) → A) (i : Fin (a+1)) :
    fixed s l m x p i = fixedEnergy (sample (U s l) m) (w s) x p i := by
  unfold fixed row
  rw [mean_comm]
  have eq : roots p = {p i} + roots (i.removeNth p) := by
    unfold roots
    rw [Fin.sum_univ_succAbove _ i]
    rfl
  have e (v : Fin m → A) : (roots p + roots v).erase (p i) =
      roots (i.removeNth p) + roots v := by
    rw [eq,add_assoc,Multiset.singleton_add,Multiset.erase_cons_head]
  simp only [fixedEnergy,sample,e,add_assoc]
  rfl

lemma variation [NeZero s.n] (h : Regime s) (hl : l < s.r) (z : Z) (p : Fin a → A)
    (m : ℕ) :
    (∀ t, |gradient (fun y => V s l m y p) t z| ≤ 2 * alpha s.r l / s.n) ∧
    (∑ t, |gradient (fun y => V s l m y p) t z|) / s.N ≤ 4*s.r := by
  let F := fun y (v : Fin m → A) => U s l y (roots p + roots v)
  let g := fun t (v : Fin m → A) => |gradient (fun y => F y v) t z|
  have e (t : Sym2 (Seat k s.r)) :
      |gradient (fun y => V s l m y p) t z| ≤ 2 * mean (g t) := by
    change |gradient (fun y => mean (fun v => F y v ^ 2)) t z| ≤ _
    rw [grad_mean s (fun y v => F y v ^ 2),← mean_const_mul]
    refine (abs_mean_le _).trans (mean_le_mean fun v => ?_)
    by_cases ht : Active t z
    · have u (x : X s) : |F x v| ≤ 1 := unit s h x _
      simp only [g,gradient,grad,ht,if_true,sq_sub_sq,abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        ((add_le_add (u _) (u _)).trans (by norm_num))) (abs_nonneg _)
    simp [g,gradient,grad,ht]
  constructor
  · intro t
    rw [mul_div_assoc]
    refine (e t).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (mean_le_mean (fun v : Fin m → A => (changes s h hl (roots p + roots v) z).1 t)).trans
      (mean_const _).le
  · rw [div_le_iff₀ (N_pos s h)]
    refine (sum_le_sum fun t _ => e t).trans ?_
    rw [← mul_sum,← mean_sum (fun v t => g t v)]
    have u := mean_le_mean (fun v : Fin m → A => (changes s h hl (roots p + roots v) z).2)
    rw [mean_const] at u
    refine (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by ring)

def gap (r : ℕ) : ℝ := (Vertex.c r / 2) * (Vertex.c r / 8) / (Vertex.c r / 2 + 4)
def slope (r l : ℕ) : ℝ := 2*l*gap r
def rootSlope (r a : ℕ) : ℝ := 2*a*(Vertex.c r / 2)
def freeErr (r l : ℕ) := slope r (l+1) * l + err r (l+1)

lemma gap_pos {r : ℕ} (hr : 2 ≤ r) : 0 < gap r := by
  have := Vertex.c_pos hr
  unfold gap
  positivity

lemma free_drift [NeZero s.n] (h : Regime s) (hl : l+1 < s.r)
    (relay : ∀ x : X s, RelayCondition (w s x) (Vertex.c s.r / 8) (Vertex.c s.r / 2))
    (z : Z) (p : Fin 0 → A) :
    slope s.r (l+1) * V s (l+1) (l+1) (family z.1 z.2) p -
      (slope s.r (l+1) * R s l (family z.1 z.2) + freeErr s.r l / s.n) ≤
      L (fun y => V s (l+1) (l+1) y p) z / s.N := by
  let x := family z.1 z.2
  have hc := Vertex.c_pos h.rank
  have hg := gap_pos h.rank
  have ep : roots p = 0 := by simp [roots]
  have t := averaged s h hl z p (m := l+1) (by omega)
  simp only [Finset.univ_eq_empty, sum_empty,add_zero] at t
  have u (i : Fin (l+1)) : gap s.r * V s (l+1) (l+1) x p -
      (gap s.r * R s l x + gap s.r * ((l:ℝ)/s.n)) ≤ free s (l+1) x p i := by
    rw [free_eq]
    have a := centered_slice_lower x (w s x) i hl.le (p := s.p)
      (by unfold Parameters.p; positivity) (h.density.trans (by norm_num))
      (by positivity) (by positivity) (fun i j => by unfold w; positivity)
      (Vertex.w_symm s x) (relay x)
    have q : s.p * (l:ℝ) / s.n ≤ (l:ℝ) / s.n :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _)
        (h.density.trans (by norm_num))) (Nat.cast_nonneg _)
    refine le_trans (sub_le_sub_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left q hg.le)) _) ?_
    rw [R,dif_pos (n_pos s h)]
    simp only [V,moment,sample,ep,zero_add,uniform]
    exact a
  have a := unrooted_drift _ _ _ _ _ _ t u
  unfold freeErr slope
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at *
  unfold x at *
  linarith only [a]

lemma root_drift [NeZero s.n] (h : Regime s) (hl : l < s.r) (ha : a < l)
    (z : Z) (p : Fin (a+1) → A) :
    rootSlope s.r (a+1) * V s l (l-(a+1)) (family z.1 z.2) p -
      (2*((a+1:ℕ):ℝ) * Real.sqrt (peak s l a (family z.1 z.2)) + err s.r l / s.n) ≤
      L (fun y => V s l (l-(a+1)) y p) z / s.N := by
  let x := family z.1 z.2
  have u (m : ℕ) (i : Fin m) : 0 ≤ free s (l:=l) x p i := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [free_eq]
      exact slice_nonneg _ _ _ (fun _ _ => by unfold w; positivity) (Vertex.w_symm s x)
  refine rooted_drift _ _ _ _ _ _ _
    (averaged s h hl z p (m := l-(a+1)) (by omega))
    (sum_nonneg fun i _ => u _ i) ?_
  intro i
  rw [fixed_eq,peak,dif_pos (n_pos s h),show l-a = l-(a+1)+1 by omega]
  unfold V
  rw [← release_sample]
  exact fixedEnergy_lower _ _ _ _ _ _ (fun _ => by unfold w; positivity)
    (unit_weight s x h.small _) (Vertex.row_lower s x h.small h.pos h.rank
      (n_pos s h) h.density (by have := h.large; linarith) _) (fun _ => unit s h x _)

open P21S2 (wavg)
variable {W : (X s → ℝ) → ℝ} {K D : ℝ}

lemma represent (hw : Admissible s W K D) :
    ∃ (B : Type) (_ : Fintype B) (μ v : B → ℝ) (f : B → X s),
      (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i * v i ^ 2 ∧
      ∀ F, W F = wavg μ v (fun i => F (f i)) := by
  obtain ⟨k,H,inst,v,_,_,_,_,hm,_,eq⟩ := hw
  let μ := fun _ : ArrS s k × H => 1 / (Fintype.card (ArrS s k) : ℝ)
  let u := fun i : ArrS s k × H => v i.1 i.2
  have e : ∑ i, μ i * u i ^ 2 = Observables.mass v := sum_mean (fun z h => v z h^2)
  refine ⟨ArrS s k × H,inferInstance,μ,u,fun i => family i.1.1 i.1.2,
    fun _ => by unfold μ; positivity,by rw [e]; exact hm,?_⟩
  intro F
  rw [eq,wavg,e,law]
  simp only [μ,u,mul_assoc]
  exact congrArg (· / Observables.mass v) (sum_mean (fun z h => v z h^2 * lift s k F z)).symm

lemma Wpos (hw : Admissible s W K D) {F : X s → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ W F := by
  obtain ⟨B,inst,μ,v,f,u,hp,e⟩ := represent s hw
  rw [e]
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (u i) (sq_nonneg _)) (h _)) hp.le

lemma Wsqrt (hw : Admissible s W K D) (F : X s → ℝ) (h : ∀ x, 0 ≤ F x) :
    W (fun x => Real.sqrt (F x)) ≤ Real.sqrt (W F) := by
  obtain ⟨B,inst,μ,v,f,u,hp,e⟩ := represent s hw
  rw [e,e]
  exact wavg_sqrt_le μ v (fun i => F (f i)) u hp (fun _ => h _)

lemma Rpos (l : ℕ) (x : X s) : 0 ≤ R s l x := by
  unfold R
  split
  · rename_i hn
    letI : NeZero s.n := ⟨hn.ne'⟩
    exact rootMax_nonneg _ _ (fun _ => abs_nonneg _)
  exact le_rfl

lemma peak_pos (l a : ℕ) (x : X s) : 0 ≤ peak s l a x := by
  unfold peak
  split
  · rename_i hn
    letI : NeZero s.n := ⟨hn.ne'⟩
    exact rootMax_nonneg _ _ fun _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)
  exact le_rfl

lemma terminal (hw : Admissible s W K D) (hn : 0 < s.n) (l : ℕ) :
    0 ≤ W (R s l) ∧ W (R s l) ≤ Real.sqrt (W (peak s l l)) := by
  letI : NeZero s.n := ⟨hn.ne'⟩
  have e : R s l = fun x => Real.sqrt (peak s l l x) := by
    funext x
    have p := Rpos s l x
    rw [R,dif_pos hn] at p ⊢
    rw [peak,dif_pos hn,Nat.sub_self]
    unfold V
    rw [terminal_square,Real.sqrt_sq p]
  exact ⟨Wpos s hw (Rpos s l),by rw [e]; exact Wsqrt s hw _ (peak_pos s l l)⟩

lemma first (hw : Admissible s W K D) (hd : s.d = s.q) : W (R s 1) = 0 := by
  obtain ⟨B,inst,μ,v,f,u,hp,e⟩ := represent s hw
  let L : InteriorLaw B := ⟨s,f,μ,v⟩
  rw [e]
  have a := L.base hd
  unfold InteriorLaw.R at a
  by_cases hn : 0 < s.n
  · rw [dif_pos hn] at a
    simp only [R,dif_pos hn]
    exact a
  simp [R,hn,wavg]

theorem finite_step [NeZero s.n] (h : Regime s) (hw : Admissible s W K D)
    (hl : l < s.r) (a : ℕ) (b c e : ℝ) (F : X s → ℝ)
    (hb : 0 < b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : ∀ x, 0 ≤ F x)
    (dr : ∀ (k : ℕ) (z : ArrS s k) (p : Fin a → A),
      b * V s l (l-a) (family z.1 z.2) p -
        (c * F (family z.1 z.2) + e / s.n) ≤
      L (fun y => V s l (l-a) y p) z / s.N) :
    0 ≤ W (peak s l a) ∧ b * W (peak s l a) ≤
      c * W F + e / s.n + K / Real.sqrt s.n +
      b * (Real.log (s.n ^ a : ℕ) / Real.sqrt s.n) +
      Drift.cost (Real.sqrt s.n) (2*alpha s.r l/s.n) (4*s.r) D := by
  refine ⟨Wpos s hw (peak_pos s l a),?_⟩
  have hn := n_pos s h
  have hB : W (fun x => |c*F x + e/s.n|) = c*W F + e/s.n := by
    obtain ⟨B,inst,μ,v,f,u,hp,eq⟩ := represent s hw
    rw [eq,eq]
    simp only [abs_of_nonneg (add_nonneg (mul_nonneg hc (hf _)) (div_nonneg he (Nat.cast_nonneg _)))]
    exact wavg_affine μ v (fun i => F (f i)) c _ hp
  obtain ⟨k,H,inst,v,G,sub,rev,loss,hm,en,eq⟩ := hw
  have bounds : Bounds (V s (a:=a) l (l-a)) (lift s k (peak s l a))
      (lift s k (fun x => c*F x + e/s.n)) s.N (2*alpha s.r l/s.n) (4*s.r) b b := by
    constructor
    · exact fun z p => (variation s h hl z p _).1
    · exact fun z p => (variation s h hl z p _).2
    · intro z i
      rw [lift,peak,dif_pos hn]
      exact le_rootMax _ _ _
    · intro z
      rw [lift,peak,dif_pos hn]
      exact rootMax_attains _ _
    · intro z p
      unfold lift
      linarith only [dr k z p]
  have t := Observables.maximum bounds (N_pos s h)
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < s.n)) (by unfold alpha; positivity)
    v G sub rev loss hm en
  rw [max_eq_left hb.le,show Fintype.card (Fin a → A) = s.n ^ a by simp] at t
  rw [← hB,eq,eq]
  exact t

lemma interior_regime (h : Regime s) {η : ℝ} (hp : η ≤ s.p)
    (hs : 8 * ((s.r-1).factorial : ℝ) ≤ Vertex.c s.r * η * s.n) :
    ∀ x : X s, RelayCondition (w s x) (Vertex.c s.r / 8) (Vertex.c s.r / 2) := by
  intro x
  exact Vertex.relay s x h.small (n_pos s h)
    (Vertex.large_row s x h.small h.pos h.rank (n_pos s h) h.density)
    (Vertex.small_corr s x h.pos h.rank (n_pos s h) hp hs)

lemma err_pos (r l : ℕ) : 0 ≤ err r l := by unfold err alpha; positivity

lemma free_step (h : Regime s) (hw : Admissible s W K D) (hl : l+1 < s.r)
    (relay : ∀ x : X s, RelayCondition (w s x) (Vertex.c s.r / 8) (Vertex.c s.r / 2)) :
    0 ≤ W (peak s (l+1) 0) ∧ slope s.r (l+1) * W (peak s (l+1) 0) ≤
      slope s.r (l+1) * W (R s l) + freeErr s.r l / s.n + K / Real.sqrt s.n +
      slope s.r (l+1) * (Real.log (s.n ^ 0 : ℕ) / Real.sqrt s.n) +
      Drift.cost (Real.sqrt s.n) (2*alpha s.r (l+1)/s.n) (4*s.r) D := by
  letI : NeZero s.n := ⟨(n_pos s h).ne'⟩
  have hg := gap_pos h.rank
  have hb : 0 < slope s.r (l+1) := by unfold slope; positivity
  exact finite_step s h hw hl 0 _ _ _ _ hb hb.le
    (add_nonneg (mul_nonneg hb.le (Nat.cast_nonneg _)) (err_pos _ _))
    (Rpos s l) (fun _ z p => free_drift s h hl relay z p)

lemma rooted_step (h : Regime s) (hw : Admissible s W K D) (hl : l < s.r) (ha : a < l) :
    0 ≤ W (peak s l (a+1)) ∧ rootSlope s.r (a+1) * W (peak s l (a+1)) ≤
      2*((a+1:ℕ):ℝ) * Real.sqrt (W (peak s l a)) + err s.r l / s.n + K / Real.sqrt s.n +
      rootSlope s.r (a+1) * (Real.log (s.n ^ (a+1) : ℕ) / Real.sqrt s.n) +
      Drift.cost (Real.sqrt s.n) (2*alpha s.r l/s.n) (4*s.r) D := by
  letI : NeZero s.n := ⟨(n_pos s h).ne'⟩
  have hc := Vertex.c_pos h.rank
  have hb : 0 < rootSlope s.r (a+1) := by unfold rootSlope; positivity
  have ht := finite_step s h hw hl (a+1) _ (2*((a+1:ℕ):ℝ)) (err s.r l)
    (fun x => Real.sqrt (peak s l a x)) hb (by positivity) (err_pos _ _)
    (fun _ => Real.sqrt_nonneg _) (fun _ z p => root_drift s h hl ha z p)
  exact ⟨ht.1,ht.2.trans (by
    gcongr
    exact Wsqrt s hw _ (peak_pos s l a))⟩

/-- Uniform control up to order r−1. The maximum is taken in each state
before applying the admissible law. -/
theorem interior (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Parameters)
    (W : ∀ n, (X (P n) → ℝ) → ℝ) (K D η : ℝ) (hη : 0 < η)
    (hu : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ (P n).d = (P n).q ∧
      0 < (P n).q ∧ 0 < (P n).A ∧ η ≤ (P n).p ∧ (P n).p ≤ 1/2)
    (hw : ∀ᶠ n in atTop, Admissible (P n) (W n) K D) :
    ∀ l, 1 ≤ l → l ≤ r-1 → Tendsto (fun n => W n (R (P n) l)) atTop (nhds 0) := by
  have hc := Vertex.c_pos hr
  have big (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)
  have ok : ∀ᶠ n in atTop, (P n).n = n ∧ (P n).r = r ∧ Regime (P n) ∧
      (∀ x : X (P n), RelayCondition (w (P n) x)
        (Vertex.c (P n).r / 8) (Vertex.c (P n).r / 2)) ∧ Admissible (P n) (W n) K D := by
    filter_upwards [hu,hw,eventually_ge_atTop r,big (4*((r-1:ℕ):ℝ)/Vertex.c r),
      big (8*((r-1).factorial:ℝ)/(Vertex.c r * η))] with n u v hn h1 h2
    obtain ⟨en,er,hd,hq,hA,hp,hp1⟩ := u
    have h : Regime (P n) := by
      refine ⟨hd,hq,by rw [er]; exact hr,by rw [er,en]; exact hn,hp1,hA,?_⟩
      rw [er,en,mul_comm (Vertex.c r)]
      exact (div_le_iff₀ hc).mp h1
    refine ⟨en,er,h,interior_regime _ h hp ?_,v⟩
    rw [er,en,mul_comm (Vertex.c r * η)]
    exact (div_le_iff₀ (by positivity)).mp h2
  have small (e : ℝ) : Tendsto (fun n : ℕ => e / (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine interior_limit r (fun l n => W n (R (P n) l))
    (fun l a n => W n (peak (P n) l a)) ?_ ?_ ?_ ?_
  · exact tendsto_const_nhds.congr' (ok.mono fun n u =>
      (first _ u.2.2.2.2 u.2.2.1.small).symm)
  · intro l _ hl
    have hg := gap_pos hr
    refine ⟨slope r (l+1),slope r (l+1),K,2*alpha r (l+1),4*r,D,_,
      by unfold slope; positivity,small (freeErr r l),?_⟩
    filter_upwards [ok] with n u
    obtain ⟨en,er,h,relay,v⟩ := u
    have t := free_step _ h v (l:=l) (by rw [er]; omega) relay
    rw [er,en] at t
    exact t
  · intro l _ hl a ha
    refine ⟨rootSlope r (a+1),K,2*alpha r (l+1),4*r,D,_,
      by unfold rootSlope; positivity,small (err r (l+1)),?_⟩
    filter_upwards [ok] with n u
    obtain ⟨en,er,h,_,v⟩ := u
    have t := rooted_step _ h v (by rw [er]; omega) ha
    rw [er,en] at t
    exact t
  · intro l _ _
    filter_upwards [ok] with n u
    exact terminal _ u.2.2.2.2 (n_pos _ u.2.2.1) _


/-- Repeated tuples contribute zero. Thus every distinct tuple is controlled
by the same state-dependent maximum used in the limit theorem. -/
theorem deviation_le (hn : 0 < s.n) (x : X s) (p : Fin l → A) (hp : Function.Injective p) :
    |C l (univ.image p) x - s.p| ≤ R s l x := by
  letI : NeZero s.n := ⟨hn.ne'⟩
  rw [R,dif_pos hn,C_image x hp]
  have t := le_rootMax (fun y (z : Fin l → A) => |U s l y (roots z)|) x p
  simpa only [U,centered_eq,if_pos hp] using t

theorem deviation_attains (hn : 0 < s.n) (hl : l ≤ s.n) (x : X s) :
    ∃ p : Fin l → A, Function.Injective p ∧ |C l (univ.image p) x - s.p| = R s l x := by
  letI : NeZero s.n := ⟨hn.ne'⟩
  obtain ⟨p,hp⟩ := rootMax_attains (fun y (z : Fin l → A) => |U s l y (roots z)|) x
  have e : |U s l x (roots p)| = R s l x := by rw [R,dif_pos hn]; exact hp
  by_cases h : Function.Injective p
  · refine ⟨p,h,?_⟩
    rw [C_image x h]
    simpa only [U,centered_eq,if_pos h] using e
  have zero : R s l x = 0 := by
    rw [← e]
    simp [U,centered_eq,P17S2.codeg,h]
  let q := Fin.castLE hl
  have hq : Function.Injective q := fun i j hij => Fin.ext (congrArg (fun x : Fin s.n => x.val) hij)
  exact ⟨q,hq,le_antisymm (deviation_le s hn x q hq) (zero.le.trans (abs_nonneg _))⟩

end
end RHM.LowerDegrees
