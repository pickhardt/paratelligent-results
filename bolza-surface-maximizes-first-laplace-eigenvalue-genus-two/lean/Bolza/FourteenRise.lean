import PeriodRise

/-! A sharper absolute bound on the rising factorial for the larger
coefficient box. For a negative starting value remove the first factor
while it is at most −1. The remaining product is bounded by a factorial.
For a positive starting value use the term of degree n in (4+1)^(n+k)
with k = floor((n+1)/4). -/
namespace Bolza.PC
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

private theorem ascend (a : ℚ) (m : ℕ) (ha : |a| ≤ (m:ℚ)) (n : ℕ) :
    |rise a n| ≤ (m.ascFactorial n : ℚ) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,prod_range_succ,abs_mul,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,mul_comm]
    apply mul_le_mul _ ih (abs_nonneg _) (by positivity)
    refine (abs_add_le a (n:ℚ)).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℚ))]
    exact add_le_add_right ha _

private theorem negative (n : ℕ) (a : ℚ) (ha : -(n:ℚ) ≤ a) (hb : a ≤ 0) :
    |rise a n| ≤ (n.factorial : ℚ) := by
  induction n generalizing a with
  | zero => simp [rise]
  | succ n ih =>
    by_cases h : a ≤ -1
    · have he : rise a (n+1) = rise (a+1) n * a := by
        rw [rise,prod_range_succ',rise]
        simp [add_assoc,add_comm,add_left_comm]
      rw [he,abs_mul,Nat.factorial_succ,Nat.cast_mul,mul_comm]
      push_cast at ha ⊢
      refine mul_le_mul ?_ (ih (a+1) (by linarith) (by linarith)) (abs_nonneg _) (by positivity)
      rw [abs_of_nonpos hb]
      linarith
    · have h₁ : |a| ≤ ((1:ℕ):ℚ) := by rw [abs_of_nonpos hb]; push_cast; linarith
      simpa using ascend a 1 h₁ (n+1)

private theorem weighted (n k : ℕ) :
    (((k+n).choose n):ℚ) * 4^n ≤ 5^(k+n) := by
  have h : (k+n).choose n * 4^n ≤ (4+1:ℕ)^(k+n) := by
    rw [add_pow]
    have l := single_le_sum (f := fun i => 4 ^ i * 1 ^ (k+n-i) * (k+n).choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show n < k+n+1 by omega))
    simpa [mul_comm] using l
  exact_mod_cast h

private theorem small_binom (n : ℕ) : ((((n+1)/4+n).choose n):ℚ) ≤ 2*(19/10)^n := by
  let k := (n+1)/4
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 4^n)
  apply (weighted n k).trans
  have h : ((5:ℚ)^(k+n))^4 ≤ (2*(19/10)^n*4^n)^4 := by
    calc
      _ = (5:ℚ)^((k+n)*4) := (pow_mul _ _ _).symm
      _ ≤ 5^(5*n+1) := pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
      _ = 5 * ((5:ℚ)^5)^n := by rw [pow_succ,pow_mul,mul_comm]
      _ ≤ 2^4 * (((19/10:ℚ)*4)^4)^n :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_assoc (2:ℚ),← mul_pow,mul_pow (2:ℚ),← pow_mul,← pow_mul,Nat.mul_comm 4 n]
  rw [show 4 = 2*2 from rfl,pow_mul,pow_mul] at h
  exact le_of_sq_le_sq (le_of_sq_le_sq h (sq_nonneg _)) (by positivity)

theorem wide_rise (m : ℤ) (n : ℕ) (lo : -(n:ℤ) ≤ m) (hi : m ≤ 2*(n:ℤ)+1) :
    |rise ((3-2*(m:ℚ))/8) n| ≤ 2*(19/10)^n * (n.factorial : ℚ) := by
  have h1 : -(n:ℚ) ≤ m := by exact_mod_cast lo
  have h2 : (m:ℚ) ≤ 2*n+1 := by exact_mod_cast hi
  have h3 : (n:ℚ) ≤ 4*(((n+1)/4:ℕ):ℚ) + 2 := by
    exact_mod_cast (show n ≤ 4*((n+1)/4)+2 by omega)
  have h4 : 0 ≤ (n:ℚ) := by positivity
  rcases le_total ((3-2*(m:ℚ))/8) 0 with h|h
  · apply (negative n _ (by linarith) h).trans
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num)))
  have a : |(3-2*(m:ℚ))/8| ≤ (((n+1)/4+1:ℕ):ℚ) := by
    rw [abs_of_nonneg h]
    push_cast
    linarith
  apply (ascend _ _ a n).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (small_binom n) (by positivity)

theorem wide_coeff (j p q r : ℕ) (hj : j < 2) :
    |coeff j p q r| ≤ (6:ℚ)*(19/10:ℚ)^(p+q+r)*((p+q+r).factorial:ℚ) /
      ((p.factorial:ℚ)*q.factorial*r.factorial) := by
  have a := wide_rise (idx j p q r) (p+q+r) (by unfold idx; omega) (by unfold idx; omega)
  have b := shift_bound (row (idx j p q r)) (idx j p q r / 4) (by unfold row; omega)
  simp only [coeff,abs_div,abs_mul, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (mul_le_mul a b (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

#print axioms wide_rise
#print axioms wide_coeff
end Bolza.PC
