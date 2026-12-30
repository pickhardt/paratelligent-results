import PeriodCoeff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! A uniform bound for the coefficients in the smaller period box.
With n = p + q + r, both signs of the initial argument of the rising
factorial are covered by |a| ≤ ⌊n/2⌋ + 1. Comparing products gives
n! times a binomial coefficient. The bound by 3^n suffices because the
sum of the three radii in this box is only 0.1225. -/
namespace Bolza.PC
open Finset
set_option maxHeartbeats 1000000

private theorem shift_up (h n : ℕ) :
    |∏ k ∈ range n, ((2*(h:ℚ)+1+8*k)/(2*(h:ℚ)+5+8*k))| ≤ 1 := by
  rw [abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) ?_
  intro k _
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

private theorem shift_down (h n : ℕ) (hh : h < 4) :
    |∏ k ∈ range n, ((2*(h:ℚ)-3-8*k)/(2*(h:ℚ)-7-8*k))| ≤ 3 := by
  have hm : (h:ℚ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hh
  cases n with
  | zero => norm_num
  | succ n =>
    rw [prod_range_succ',abs_mul]
    apply le_trans _ (show (1:ℚ)*3 ≤ 3 by norm_num)
    refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
    · rw [abs_prod]
      refine prod_le_one (fun _ _ => abs_nonneg _) ?_
      intro k _
      have pos : 0 ≤ (k:ℚ) := by positivity
      push_cast
      rw [abs_div,abs_of_neg (by linarith),abs_of_neg (by linarith),
        div_le_iff₀ (by linarith)]
      linarith
    · rw [abs_div,abs_of_neg (a := 2*(h:ℚ)-7-8*(0:ℕ)) (by push_cast; linarith),
        div_le_iff₀ (by push_cast; linarith),abs_le]
      push_cast
      constructor <;> linarith

theorem shift_bound (h : ℕ) (t : ℤ) (hh : h < 4) : |shift h t| ≤ 3 := by
  rw [shift,abs_mul]
  simpa only [one_mul] using
    mul_le_mul (shift_up h t.toNat) (shift_down h (-t).toNat hh) (abs_nonneg _) zero_le_one

private theorem rise_asc (a : ℚ) (m : ℕ) (ha : |a| ≤ (m:ℚ)) (n : ℕ) :
    |rise a n| ≤ (m.ascFactorial n : ℚ) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,prod_range_succ,abs_mul,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,mul_comm]
    apply mul_le_mul _ ih (abs_nonneg _) (by positivity)
    refine (abs_add_le a (n:ℚ)).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℚ))]
    exact add_le_add_right ha _

private theorem central (n : ℕ) : (((n/2+n).choose n):ℚ) ≤ 3^n := by
  by_cases z : n = 0
  · subst n; norm_num
  have h : (((n/2+n).choose n):ℚ) ≤ 2^(n/2+n) := by
    exact_mod_cast (Nat.choose_le_two_pow (n/2+n) n (by omega)).le
  apply h.trans
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ((2:ℚ)^(n/2+n))^2 = 2^((n/2+n)*2) := (pow_mul _ _ _).symm
    _ ≤ 2^(3*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((2:ℚ)^3)^n := pow_mul _ _ _
    _ ≤ ((3:ℚ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((3:ℚ)^n)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

theorem rise_bound (m : ℤ) (n : ℕ) (lo : -(n:ℤ) ≤ m) (hi : m ≤ 2*(n:ℤ)+1) :
    |rise ((3-2*(m:ℚ))/8) n| ≤ 3^n * (n.factorial : ℚ) := by
  have h1 : -(n:ℚ) ≤ m := by exact_mod_cast lo
  have h2 : (m:ℚ) ≤ 2*n+1 := by exact_mod_cast hi
  have h3 : (n:ℚ) ≤ 2*((n/2:ℕ):ℚ) + 1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have h4 : 0 ≤ (n:ℚ) := by positivity
  have a : |(3-2*(m:ℚ))/8| ≤ ((n/2+1:ℕ):ℚ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  apply (rise_asc _ _ a n).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (central n) (by positivity)

theorem coeff_bound (j p q r : ℕ) (hj : j < 2) :
    |coeff j p q r| ≤ (6:ℚ)*3^(p+q+r)*((p+q+r).factorial:ℚ) /
      ((p.factorial:ℚ)*q.factorial*r.factorial) := by
  have a := rise_bound (idx j p q r) (p+q+r) (by unfold idx; omega) (by unfold idx; omega)
  have b := shift_bound (row (idx j p q r)) (idx j p q r / 4) (by unfold row; omega)
  simp only [coeff,abs_div,abs_mul, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (mul_le_mul a b (abs_nonneg _) (by positivity)).trans
  rw [mul_comm _ 3,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (by positivity)

#print axioms coeff_bound
end Bolza.PC
