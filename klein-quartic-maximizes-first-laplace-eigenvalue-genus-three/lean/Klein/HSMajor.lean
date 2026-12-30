import HSAnalytic

/-! # Positive block estimates

The disk has radius 1/4. For the positive Laplace spectrum the ordinary
hypergeometric coefficients in the crossed channel are nonnegative.
Expanding the two powers of 1/(1-z) and replacing all signs by plus
therefore gives a summable majorant. Its value is 16/9 times the
hypergeometric block evaluated at z = −1/2, where z/(z−1) = 1/3.
-/
namespace Klein.KMP.Normal
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

def pack : ℕ × ℕ ≃ ((m : ℕ) × Fin (m+1)) where
  toFun p := ⟨p.1+p.2,⟨p.1,by omega⟩⟩
  invFun p := (p.2,p.1-p.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by
    rintro ⟨m,⟨i,hi⟩⟩
    dsimp
    have e : i+(m-i) = m := by omega
    apply Sigma.ext e
    exact (Fin.heq_ext_iff (congrArg Nat.succ e)).mpr rfl

theorem rows {A : Type} [NormedAddCommGroup A] [CompleteSpace A]
    {f : ℕ × ℕ → A} {g : ℕ → A} {v : A} (sf : Summable f)
    (hg : HasSum g v) (e : ∀ i, HasSum (fun j => f (i,j)) (g i)) : HasSum f v := by
  have h := sf.hasSum.prod_fiberwise e
  rw [← h.unique hg]
  exact sf.hasSum

theorem collect {A : Type} [NormedAddCommGroup A]
    {f : ℕ × ℕ → A} {v : A} (h : HasSum f v) :
    HasSum (fun m => ∑ i ∈ range (m+1), f (i,m-i)) v := by
  apply (pack.symm.hasSum_iff.mpr h).sigma
  intro m
  rw [sum_range]
  exact hasSum_fintype _

def P (x : ℝ) (a : ℕ) :=
  (∏ k ∈ range a, (x+(k:ℝ)*(k+1))) / (a.factorial:ℝ)^2

theorem Ppos {x : ℝ} (hx : 0 ≤ x) (a : ℕ) : 0 ≤ P x a := by
  unfold P
  positivity

def bin (a b : ℕ) : ℝ := Nat.choose (b+(a+1)) (a+1)
theorem bin_eq {m a : ℕ} (h : a ≤ m) : bin a (m-a) = (Nat.choose (m+1) (m-a):ℝ) := by
  rw [bin,show m-a+(a+1) = m+1 by omega,← Nat.choose_symm (show a+1 ≤ m+1 by omega),
    show m+1-(a+1) = m-a by omega]

def bound (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  bin p.1 p.2 * (1/4:ℝ)^p.2 * (P x p.1 * (1/4:ℝ)^p.1)
def envelope (x : ℝ) (m : ℕ) := ∑ a ∈ range (m+1), bound x (a,m-a)
def value (x : ℝ) := ∑' a, P x a * (1/3:ℝ)^a
def AtThird (x : ℝ) : Prop := Summable (fun a => P x a * (1/3:ℝ)^a)

theorem bpos {x : ℝ} (hx : 0 ≤ x) (p : ℕ × ℕ) : 0 ≤ bound x p := by
  unfold bound bin
  have h := Ppos hx p.1
  positivity

theorem envelope_pos {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 ≤ envelope x m :=
  sum_nonneg fun _ _ => bpos hx _

theorem bound_sum {x : ℝ} (hx : 0 ≤ x) (h : AtThird x) :
    HasSum (bound x) (16/9 * value x) := by
  have row (i : ℕ) : HasSum (fun j => bound x (i,j)) (16/9 * (P x i * (1/3:ℝ)^i)) := by
    have r := (hasSum_choose_mul_geometric_of_norm_lt_one (i+1)
      (by norm_num : ‖(1/4:ℝ)‖ < 1)).mul_right (P x i * (1/4:ℝ)^i)
    have e : 1 / (1-(1/4:ℝ))^(i+1+1) * (P x i * (1/4:ℝ)^i) =
        16/9 * (P x i * (1/3:ℝ)^i) := by
      rw [pow_succ,pow_succ, show (1/3:ℝ) = (1/4)/(1-1/4) by norm_num,div_pow]
      have p : (1-(1/4:ℝ))^i ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      ring
    rw [e] at r
    exact r
  have t := (show Summable _ from h).hasSum.mul_left (16/9:ℝ)
  refine rows ?_ t row
  rw [summable_prod_of_nonneg (bpos hx)]
  exact ⟨fun i => (row i).summable, by simp_rw [fun i => (row i).tsum_eq];exact t.summable⟩

theorem bound_one {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : ‖z‖ ≤ 1/4) (a b : ℕ) :
    ‖(bin a b : ℂ) * z^b * ((P x a : ℂ) * (-z)^a)‖ ≤ bound x (a,b) := by
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_of_nonneg (Ppos hx a),
    Complex.norm_of_nonneg (show 0 ≤ bin a b by unfold bin; positivity),bound]
  have := Ppos hx a
  have : 0 ≤ bin a b := by unfold bin; positivity
  gcongr

theorem collect_crossed (x : ℝ) (z : ℂ) (m : ℕ) :
    (crossed m x : ℂ) * z^m =
      ∑ a ∈ range (m+1), (bin a (m-a):ℂ)*z^(m-a)*((P x a:ℂ)*(-z)^a) := by
  rw [crossed,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro a ha
  have h : a ≤ m := by simp at ha;omega
  rw [bin_eq h,P,neg_pow,← mul_assoc,show z^m = z^(m-a)*z^a by rw [← pow_add,Nat.sub_add_cancel h]]
  push_cast
  ring

theorem major {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : ‖z‖ ≤ 1/4) (m : ℕ) :
    ‖(crossed m x : ℂ)*z^m‖ ≤ envelope x m := by
  rw [collect_crossed]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => bound_one hx hz _ _)

#print axioms bound_sum
#print axioms major
end
end Klein.KMP.Normal
