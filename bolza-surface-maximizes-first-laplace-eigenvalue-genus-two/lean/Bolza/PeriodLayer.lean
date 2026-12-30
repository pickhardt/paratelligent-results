import PeriodCoeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total-degree majorization of the period expansion. Two successive
binomial expansions give the exact sum over all triples. The restriction
to a specified cohomology row only decreases the absolute sum. -/
namespace Bolza.PC
open Finset
set_option maxHeartbeats 1000000

private theorem choose_pair {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n-p) :
    (n.choose p : ℚ) * ((n-p).choose q : ℚ) =
    (n.factorial : ℚ) / ((p.factorial:ℚ)*q.factorial*(n-p-q).factorial) := by
  have f (i : ℕ) : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [Nat.cast_choose ℚ hp, Nat.cast_choose ℚ hq]
  field_simp [f]
  ring

theorem layer_multinomial (n : ℕ) (s b c e : ℚ) :
    layer (fun p q r => s * (n.factorial : ℚ) /
      ((p.factorial:ℚ)*q.factorial*r.factorial) * b^p * c^q * e^r) n =
    s * (b + (c + e))^n := by
  unfold layer
  rw [add_pow b, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp' := Nat.le_of_lt_succ (mem_range.mp hp)
  rw [add_pow c, mul_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro q hq
  have hq' := Nat.le_of_lt_succ (mem_range.mp hq)
  dsimp only
  rw [mul_div_assoc, ← choose_pair hp' hq']
  ring

theorem maj_nonneg (h j n : ℕ) : 0 ≤ maj h j n := by
  unfold maj layer
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro q _
  unfold quad
  split <;> positivity

theorem maj_bound
    (bc : ∀ (j p q r : ℕ), j < 2 →
      |coeff j p q r| ≤ (6:ℚ)*3^(p+q+r)*((p+q+r).factorial:ℚ) /
        ((p.factorial:ℚ)*q.factorial*r.factorial))
    (h j n : ℕ) (hj : j < 2) : maj h j n ≤ (6:ℚ) * (147/400:ℚ)^n := by
  rw [show (147/400:ℚ) = 3 * (45/1000 + (64/1000 + 135/10000)) by norm_num,
    mul_pow, ← mul_assoc, ← layer_multinomial]
  unfold maj layer
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  have hn : p + q + (n-p-q) = n := by
    have := mem_range.mp hp
    have := mem_range.mp hq
    omega
  have a := bc j p q (n-p-q) hj
  rw [hn] at a
  unfold quad
  split
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity))
        (by positivity)) (by positivity)
  · positivity

#print axioms layer_multinomial
#print axioms maj_bound
end Bolza.PC
