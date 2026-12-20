import RHM.Correlation.Coordinates
namespace RHM.Correlation
open Finset Parts.P20S2 Codegree P12S1 Seats
noncomputable section
variable (s : Parameters)
local notation "A" => Fin s.n
local notation "X" => State s.n s.r s.d
local notation "T" => Fin (s.r-1) → Fin s.n
local notation "J" => Fin (s.r-1)

def exchange (b : J) (p : T × A) : T × A := (Function.update p.1 b p.2,p.1 b)

lemma exchange_twice (b : J) : Function.Involutive (exchange s b) := by
  rintro ⟨a,v⟩
  simp [exchange]

lemma pairMean (f : T → A → ℝ) :
    mean (fun p : T × A => f p.1 p.2) = mean (fun a => mean (f a)) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm]

lemma incoming_symm (x : X) (b : J) (f g : T → ℝ) :
    mean (fun a : T => mean fun v => f a * (w s x (a b) v * g (Function.update a b v))) =
    mean (fun a : T => mean fun v => g a * (w s x (a b) v * f (Function.update a b v))) := by
  let F := fun (p : T × A) => f p.1 * (w s x (p.1 b) p.2 * g (Function.update p.1 b p.2))
  rw [← pairMean s (fun a v => f a * (w s x (a b) v * g (Function.update a b v))),
      ← pairMean s (fun a v => g a * (w s x (a b) v * f (Function.update a b v)))]
  change mean F = _
  unfold mean
  rw [← Equiv.sum_comp (exchange_twice s b).toPerm F]
  congr 1
  apply sum_congr rfl
  rintro ⟨a,v⟩ _
  change F (exchange s b (a,v)) = _
  simp [F,exchange]
  rw [Vertex.w_symm s x v (a b)]
  ring

def H (x : X) (i j : A) := mean fun a : T => centered s i a x * free s x j a

lemma mean_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => ∑ b, f a b) = ∑ b, mean fun a => f a b := by
  unfold mean
  rw [sum_comm,← sum_div]

lemma H_symm (x : X) (i j : A) : H s x i j = H s x j i := by
  unfold H free
  simp only [mul_sum,mean_sum]
  apply sum_congr rfl
  intro b _
  simp only [K_split,Function.update_eq_self,mul_sub,mean_sub,← mean_const_mul]
  rw [incoming_symm s x b (fun a => centered s i a x) (fun a => centered s j a x)]
  congr 1
  apply congrArg mean
  funext a
  ring

lemma root_mean (x : X) (i j : A) :
    mean (fun a : T => centered s i a x * K s x (fun v => centered s v a x) j) =
      rightAct (K s x) (B s x) i j := by
  have e (u : A → ℝ) : K s x u j = mean (fun v => w s x j v * (u j - u v)) := by
    simp [K,mean]
  unfold rightAct
  simp_rw [e,← mean_const_mul]
  rw [mean_comm (fun (a : T) v => centered s i a x *
    (w s x j v * (centered s j a x - centered s v a x)))]
  apply congrArg mean
  funext v
  rw [show B s x i j - B s x i v = mean (fun a : T =>
    centered s i a x * centered s j a x - centered s i a x * centered s v a x) from
      (mean_sub _ _).symm, ← mean_const_mul]
  apply congrArg mean
  funext a
  ring

lemma coord_mean (x : X) (i j : A) :
    mean (fun a : T => centered s i a x * coord s x j a) =
      rightAct (K s x) (B s x) i j + H s x i j := by
  simp only [coord,mul_add,mean_add,root_mean,H]

def penalty (r : ℕ) : ℝ :=
  (((r-1).choose 2 + (r-1) : ℕ):ℝ)*((r:ℝ)+r)

theorem drift [NeZero s.n] {k : ℕ} (hr : 2 ≤ s.r) (hq : 0 < s.q)
    (hd : s.d = s.q) (hA : 0 < s.A) (hp : s.p ≤ 1)
    (z : SimpleArr s.n s.d k s.r) (i j : A) (hij : i ≠ j) :
    let x := family z.val z.property
    |L (fun y => B s y i j) z / s.N -
      (leftAct (K s x) (B s x) i j + rightAct (K s x) (B s x) i j + 2*H s x i j)| ≤
      ((s.r:ℝ)*s.r+s.r + 2*cost s.r + 2*penalty s.r)/s.n := by
  intro x
  have b (u v : A) := coord_cost s hr x hq v _ (centered_unit s x hp u)
  have t := b i j
  have u := b j i
  simp only [mul_sub,mean_sub,coord_mean] at t u
  have sym : rightAct (K s x) (B s x) j i = leftAct (K s x) (B s x) i j := by
    have e : B s x j = fun l => B s x l j :=
      funext fun l => gram_symm (fun v a => centered s v a x) j l
    rw [rightAct,leftAct,e]
  rw [sym,H_symm s x j i] at u
  have h := corr_expanded s hr hq hd hA hp z i j hij
  unfold expanded at h
  rw [mean_add] at h
  rw [add_div, two_mul (penalty _),add_div (penalty _) (penalty _)]
  unfold penalty
  simp only [abs_le] at h t u ⊢
  constructor <;> linarith

end
end RHM.Correlation
