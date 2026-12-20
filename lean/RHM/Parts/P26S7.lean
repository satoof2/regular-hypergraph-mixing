import RHM.Parts.P20S9
import RHM.Parts.P23S5
import RHM.Parts.P23S6
import RHM.Parts.P26S5

namespace RHM.Parts.P26S7
open Filter P12S1 P19S1 P23S1 P26S5 Seats MatrixBounds
open Pairs (reduced reduced_feasible)
noncomputable section

lemma half (s : Parameters) (hn : 0 < s.n) : s.p ≤ 1/2 := by
  have hq : 2*s.q ≤ s.D := by unfold Parameters.q; omega
  have hc : (s.r-1).factorial * (2*s.q) ≤ s.n^(s.r-1) := by
    refine (Nat.mul_le_mul_left _ hq).trans ?_
    unfold Parameters.D
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  unfold Parameters.p
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_assoc, mul_comm (s.q:ℝ)]
  exact_mod_cast hc

variable {r m k : ℕ} {η : ℝ}

def bound (s : Parameters) (m : ℕ) (hm : 0 < m) (z : ArrS s k) :=
  P23S3.cost s.n (m+1) (m-1) s.p (16 * lift s k (P23S5.delta s m hm) z)

lemma nonneg (s : Parameters) (hm : 0 < m) (z : ArrS s k) :
    0 ≤ bound s m hm z := by
  have h : 0 ≤ lift s k (P23S5.delta s m hm) z := P23S5.delta_nonneg _ _ _ _
  unfold bound P23S3.cost
  positivity

theorem finite (s : Parameters) (hm : 0 < m) (er : s.r = m+1)
    (hd : s.d = s.q) (hq : 0 < s.q) (room : m-1+4*(m+1) ≤ s.n)
    (z : ArrS s k) (R : Roots s) :
    traceFour (seatG s z R.val) / (Squares.N s.n s.d)^4 ≤ bound s m hm z := by
  rcases s with ⟨n,t,d⟩
  change t = m+1 at er
  subst t
  change m-1+4*(m+1) ≤ n at room
  rw [← hd] at hq
  have dp : 0 < d := hq
  have np : 0 < n := by omega
  exact (P23S5.normalized_traces z hm np dp room hd.symm (density_le_one _)).2 R

/-- A single test in the quantifiers of TraceControl, including its own
proof of positivity of the normalization. -/
structure Test (r : ℕ) (η : ℝ) where
  a : Parameters
  rank : a.r = r
  feasible : Feasible a
  density : η ≤ a.p
  hN : 0 < Squares.N (reduced a).n (reduced a).d
  f : X (reduced a) → ℝ
  hs : 0 < S (k := a.N/a.r) f
  hj : J _ f hN hs ≤ 4*((reduced a).r:ℝ)+4

abbrev Test.s (u : Test r η) := reduced u.a
abbrev Test.blocks (u : Test r η) := u.a.N/u.a.r
def Test.law (u : Test r η) (U : X u.s → ℝ) :=
  starValue u.s u.f (lift u.s u.blocks U)

lemma Test.admissible (u : Test r η) (g : Regime u.s) :
    Admissible u.s u.law (4*r+4) (4*r) := by
  have j : J u.s.N u.f (N_pos _ g) u.hs ≤ 4*(u.s.r:ℝ)+4 := by
    simp only [J, P25S5.clock _ g]
    exact u.hj
  have eq : u.law = (fun U => ∑ z : ArrS u.s u.blocks,
      P23S6.weight u.f z * U (family z.val z.property)) := by
    funext U
    exact (P23S6.state_average u.f u.hs U).symm
  rw [eq]
  have a := P23S6.weight_admissible u.f g u.hs j
  rw [show (u.s.r:ℝ) = r by exact_mod_cast (show u.s.r = r from u.rank)] at a
  exact a

def Peak (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ u : ℕ → Test r η, (∀ i, i ≤ (u i).a.n) →
    Tendsto (fun i => (u i).law (Correlation.peakB (u i).s)) atTop (nhds 0)

/-- The hypotheses for applying general interior concentration to the star law. -/
theorem inputs (u : ℕ → Test r η) (size : ∀ i, i ≤ (u i).a.n) :
    2 ≤ r ∧ Tendsto (fun i => (u i).s.n) atTop atTop ∧
    P20S9.Interior r (fun i => (u i).s) η ∧
    ∀ᶠ i in atTop, Admissible (u i).s (u i).law (4*r+4) (4*r) := by
  let P := fun i => (u i).s
  have hr : 2 ≤ r := (u 0).rank ▸ (u 0).feasible.uniformity
  have hn : Tendsto (fun i => (P i).n) atTop atTop :=
    tendsto_atTop_mono size tendsto_id
  have hp (i) : η ≤ (P i).p := by
    rw [show (P i).p = (u i).a.p from reduced_density _]
    exact (u i).density
  have hu : P20S9.Interior r P η := by
    apply Eventually.of_forall
    intro i
    have hf : Feasible (P i) := reduced_feasible _ (u i).feasible
    obtain ⟨x,_,_⟩ := hf.two_states
    obtain ⟨n,q⟩ := Pairs.sizes _ hf
    exact ⟨(u i).rank,reduced_small _,q,(P i).A_pos hf x,hp i,half _ (by omega)⟩
  have hw : ∀ᶠ i in atTop, Admissible (P i) (u i).law
      (4*(r:ℝ)+4) (4*(r:ℝ)) := by
    have hc := Vertex.c_pos hr
    have big := (tendsto_natCast_atTop_atTop.comp hn : Tendsto
      (fun i => ((P i).n:ℝ)) atTop atTop).eventually
        (eventually_ge_atTop (4*((r-1:ℕ):ℝ)/Vertex.c r))
    filter_upwards [hu,big,hn.eventually (eventually_ge_atTop r)] with i v b n
    obtain ⟨er,hd,hq,hA,_,hdens⟩ := v
    apply Test.admissible
    change Regime (P i)
    refine ⟨hd,hq,by rw [er]; exact hr,by rw [er]; exact n,hdens,hA,?_⟩
    rw [er,mul_comm (Vertex.c r)]
    exact (div_le_iff₀ hc).mp b
  exact ⟨hr,hn,hu,hw⟩

theorem average_zero (hm : 0 < m) (h : Peak (m+1)) (hη : 0 < η)
    (u : ℕ → Test (m+1) η) (size : ∀ i, i ≤ (u i).a.n) :
    Tendsto (fun i => starValue (u i).s (u i).f
      (bound (k := (u i).blocks) (u i).s m hm)) atTop (nhds 0) := by
  let P := fun i => (u i).s
  obtain ⟨hr,hn,hu,hw⟩ := inputs u size
  have z := P20S9.union_zero (L := fun i => (u i).law) hr hη
    (K := 4*((m+1:ℕ):ℝ)+4) (D := 4*((m+1:ℕ):ℝ)) (by positivity) (by positivity)
    hn hu hw (h η hη u size) (P23S5.gCases m hm)
  exact P23S6.average_cost_tendsto P (fun i => (u i).blocks) (fun i => (u i).f)
    (fun i => (u i).hs) (fun i => lift (P i) (u i).blocks (P23S5.delta (P i) m hm))
    (a := 16) (C := (((4*(m+1)).choose 2 + 4*(m+1)*(m-1) : ℕ) : ℝ))
    hn hη (by norm_num) (by positivity) (hu.mono fun _ a => a.2.2.2.2.1)
    (fun i z => P23S5.delta_nonneg _ _ _ _) z

theorem trace_control (h : Peak r) : TraceControl r := by
  intro η hη e he
  by_contra fail
  have bad (i : ℕ) : ∃ u : Test r η, i ≤ u.a.n ∧
      ¬ ∃ T : ArrS u.s u.blocks → ℝ, (∀ z, 0 ≤ T z) ∧
        (∀ z (R : Roots u.s), traceFour (seatG u.s z R.val) /
          (Squares.N u.s.n u.s.d)^4 ≤ T z) ∧ starValue u.s u.f T ≤ e := by
    have b := not_exists.mp fail i
    push_neg at b
    obtain ⟨a,er,hf,n,p,hN,b⟩ := b
    unfold TraceBudget at b
    obtain ⟨f,b⟩ := not_forall.mp b
    obtain ⟨hs,b⟩ := not_forall.mp b
    obtain ⟨hj,b⟩ := Classical.not_imp.mp b
    exact ⟨⟨a,er,hf,p,hN,f,hs,hj⟩,n,b⟩
  choose u hu using bad
  have hr : 2 ≤ r := (u 0).rank ▸ (u 0).feasible.uniformity
  cases r with
  | zero => omega
  | succ m =>
    have hm : 0 < m := by omega
    have lim := average_zero hm h hη u (fun i => (hu i).1)
    obtain ⟨i,small,large⟩ := ((lim.eventually (gt_mem_nhds he)).and
      (eventually_ge_atTop (m-1+4*(m+1)))).exists
    have hf := reduced_feasible _ (u i).feasible
    exact (hu i).2 ⟨bound (u i).s m hm, nonneg _ hm,
      finite _ hm (u i).rank (reduced_small _) (Pairs.sizes _ hf).2
        (large.trans (hu i).1), small.le⟩

end
end RHM.Parts.P26S7
