import PeriodCoeff

/-! A scaled natural-number majorant for the first twenty layers.

To check the eight rational bounds by kernel reduction, take absolute
values before multiplication. This gives an integer numerator and
denominator for each summand. Round the scaled summand up using the
successor of its Euclidean quotient. The comparison is proved once for
all parameters. Only eight closed inequalities between natural numbers
remain to be checked. -/
namespace Bolza.PC.IntegerMajorant
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def prod (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 1
 | n+1 => prod f n * f n

def sum (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => sum f n + f n

def numR (m : ℤ) (n : ℕ) := prod (fun k => (3 - 2*m + 8*k).natAbs) n

def numS (h : ℕ) (t : ℤ) :=
  prod (fun k => 2*h+1+8*k) t.toNat * prod (fun k => (2*(h:ℤ)-3-8*k).natAbs) (-t).toNat

def denS (h : ℕ) (t : ℤ) :=
  prod (fun k => 2*h+5+8*k) t.toNat * prod (fun k => (2*(h:ℤ)-7-8*k).natAbs) (-t).toNat

def scale : ℕ := 10^18

/-- A strict upper bound after scaling when the denominator is positive. -/
def upper (a b : ℕ) := a * scale / b + 1

def term (h j p q r : ℕ) :=
  let m := idx j p q r
  if row m = h then
    upper (numR m (p+q+r) * numS h (m/4) * 45^p * 64^q * 135^r)
      (8^(p+q+r) * denS h (m/4) * (p.factorial*q.factorial*r.factorial) *
        1000^p * 1000^q * 10000^r)
  else 0

def subtotal (h j n : ℕ) := sum (fun p => sum (fun q => term h j p q (n-p-q)) (n-p+1)) (n+1)

def total (h j : ℕ) := sum (fun n => subtotal h j (n+1)) 20

theorem prod_eq (f : ℕ → ℕ) (n : ℕ) : prod f n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp [prod]
  | succ n ih => rw [prod, ih, Finset.prod_range_succ]

theorem sum_eq (f : ℕ → ℕ) (n : ℕ) : sum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, ih, Finset.sum_range_succ]

theorem rise_abs (m : ℤ) (n : ℕ) :
    |rise ((3-2*(m:ℚ))/8) n| = (numR m n : ℚ) / 8^n := by
  rw [rise, Finset.abs_prod, numR, prod_eq, Nat.cast_prod, show (8:ℚ)^n = ∏ _ ∈ range n, (8:ℚ) by simp,
    ← prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.cast_natAbs, Int.cast_abs]
  push_cast
  rw [show (3 - 2 * (m:ℚ)) / 8 + i = (3 - 2 * m + 8 * i)/8 by ring, abs_div]
  norm_num

theorem shift_abs (h : ℕ) (t : ℤ) :
    |shift h t| = (numS h t : ℚ) / denS h t := by
  rw [shift, abs_mul, Finset.abs_prod, Finset.abs_prod, numS, denS, Nat.cast_mul,
    Nat.cast_mul, ← div_mul_div_comm]
  congr 1
  · rw [prod_eq, prod_eq, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    rfl
  · rw [prod_eq, prod_eq, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [abs_div, Int.cast_natAbs, Int.cast_abs, Int.cast_natAbs, Int.cast_abs]
    push_cast
    rfl

theorem upper_bound (a b : ℕ) : (a:ℚ) / b ≤ (upper a b : ℚ) / scale := by
  have hp : (0:ℚ) < scale := by norm_num [scale]
  by_cases hb : b = 0
  · rw [hb, Nat.cast_zero, div_zero]
    exact div_nonneg (Nat.cast_nonneg _) hp.le
  have h := Nat.lt_mul_div_succ (a * scale) (Nat.pos_of_ne_zero hb)
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb) hp, mul_comm (upper a b:ℚ)]
  exact_mod_cast h.le

theorem quad_bound (h j p q r : ℕ) :
    quad h j p q r ≤ (term h j p q r : ℚ) / scale := by
  unfold quad term
  dsimp only
  split
  · next e =>
    rw [coeff]
    rw [abs_div, abs_mul, rise_abs, shift_abs, e, abs_of_nonneg (by positivity : (0:ℚ) ≤
      (p.factorial:ℚ)*q.factorial*r.factorial), div_mul_div_comm, div_div,
      div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    apply le_trans _ (upper_bound _ _)
    push_cast
    exact le_rfl
  · simp

theorem part_bound (h j : ℕ) : part h j ≤ (total h j : ℚ) / scale := by
  unfold part total maj layer subtotal
  simp only [sum_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun p _ =>
    Finset.sum_le_sum (fun q _ => quad_bound h j p q _)))

theorem cap00 : total 0 0 ≤ 505021900000000 := by decide +kernel
theorem cap01 : total 0 1 ≤ 5208709900000000 := by decide +kernel
theorem cap10 : total 1 0 ≤ 8098246900000000 := by decide +kernel
theorem cap11 : total 1 1 ≤ 175438900000000 := by decide +kernel
theorem cap20 : total 2 0 ≤ 5908714900000000 := by decide +kernel
theorem cap21 : total 2 1 ≤ 8077653900000000 := by decide +kernel
theorem cap30 : total 3 0 ≤ 26058315900000000 := by decide +kernel
theorem cap31 : total 3 1 ≤ 17652789900000000 := by decide +kernel

theorem cap_bound (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    ∃ b : ℕ, total h j ≤ b ∧ (b:ℚ) / scale + 71 / (10^10:ℚ) ≤ eps h j := by
  have k : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  have l : j = 0 ∨ j = 1 := by omega
  rcases k with rfl|rfl|rfl|rfl <;> rcases l with rfl|rfl
  · exact ⟨_,cap00,by norm_num [scale,eps]⟩
  · exact ⟨_,cap01,by norm_num [scale,eps]⟩
  · exact ⟨_,cap10,by norm_num [scale,eps]⟩
  · exact ⟨_,cap11,by norm_num [scale,eps]⟩
  · exact ⟨_,cap20,by norm_num [scale,eps]⟩
  · exact ⟨_,cap21,by norm_num [scale,eps]⟩
  · exact ⟨_,cap30,by norm_num [scale,eps]⟩
  · exact ⟨_,cap31,by norm_num [scale,eps]⟩

end Bolza.PC.IntegerMajorant

namespace Bolza.PC
open IntegerMajorant

theorem part_cap (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    part h j + 71 / (10^10:ℚ) ≤ eps h j := by
  obtain ⟨b, hb, hu⟩ := cap_bound h j hh hj
  apply le_trans _ hu
  refine add_le_add ?_ le_rfl
  apply le_trans (part_bound h j)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg scale)

#print axioms part_cap
end Bolza.PC
