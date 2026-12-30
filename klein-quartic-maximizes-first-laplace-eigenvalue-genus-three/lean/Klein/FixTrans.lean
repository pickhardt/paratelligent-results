import Fix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
Interval enclosures for the elementary functions in the subdivision test.
After division by 512 the argument has absolute value at most 1/16.
We certify the Taylor polynomial in Horner form and restore the scale by
nine squarings. A single trial logarithm, of arbitrary accuracy, gives two
rigorous bounds via log s ≤ s-1 applied to reciprocal ratios.
-/

namespace Klein.Fix.B
open Real Finset
set_option maxHeartbeats 2000000

private noncomputable def horner (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, k => 1 + x * horner x n (k+1) / (k+1:ℕ)

private theorem horner_sum (x : ℝ) (n k : ℕ) :
    (x^k/k.factorial) * horner x n k =
      ∑ j ∈ range (n+1), x^(k+j) / (k+j).factorial := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm k _ 1, Nat.add_assoc] 
    have eq : (∑ j ∈ range (n+1), x^(k+(j+1)) / (k+(j+1)).factorial) =
        (x^(k+1)/(k+1).factorial) * horner x n (k+1) := by
      rw [ih]
      exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]
    rw [eq,pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem horner_error {x : ℝ} (h : |x| ≤ 1/16) :
    |Real.exp x - horner x 11 0| * (2^80:ℝ) ≤ 10 := by
  have p := Real.exp_bound (show |x| ≤ 1 by linarith) (n:=12) (by decide)
  have e := horner_sum x 11 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,Nat.zero_add] at e
  rw [e]
  apply (mul_le_mul_of_nonneg_right p (by norm_num : (0:ℝ) ≤ 2^80)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h 12) (by positivity)) (by norm_num : (0:ℝ) ≤ 2^80)).trans
  norm_num [Nat.factorial]

private theorem tangents {x : ℝ} (hx : 0 < x) (t : ℝ) :
    t + 1 - Real.exp t/x ≤ Real.log x ∧ Real.log x ≤ t + x/Real.exp t - 1 := by
  have a := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos t) hx)
  have b := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos t))
  rw [Real.log_div (Real.exp_pos t).ne' hx.ne',Real.log_exp] at a
  rw [Real.log_div hx.ne' (Real.exp_pos t).ne',Real.log_exp] at b
  constructor <;> linarith only [a,b]

private theorem nested_has {a : B} {x : ℝ} (h : a.Has x) (n k : ℕ) :
    (nested a n k).Has (horner x n k) := by
  have one : (ofInt 1).Has 1 := by simpa using Has.ofInt 1
  induction n generalizing k with
  | zero => exact one
  | succ n ih =>
    rw [nested,horner]
    exact one.add ((h.mul (ih (k+1))).divNat _ (by omega))

private theorem square_has {a : B} {x : ℝ} (h : a.Has (Real.exp x)) (n : ℕ) :
    (squarings a n).Has (Real.exp (2^n*x)) := by
  induction n with
  | zero => simpa [squarings] using h
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*x = 2^n*x+2^n*x by rw [pow_succ]; ring,Real.exp_add]
    exact ih.mul ih

private theorem invalid (x : ℝ) : outOfRange.Has x := by
  intro h; contradiction

theorem Has.exp {a : B} {x : ℝ} (ha : a.Has x) : a.exp.Has (Real.exp x) := by
  rw [B.exp]
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have l : -32 * (unit:ℝ) ≤ a.l := by exact_mod_cast h.2.1
    have u : (a.h:ℝ) ≤ 32 * (unit:ℝ) := by exact_mod_cast h.2.2
    have range : |x/512| ≤ 1/16 := by
      have lo := le_of_mul_le_mul_right (l.trans (ha h.1).1) unit_pos
      have hi := le_of_mul_le_mul_right ((ha h.1).2.trans u) unit_pos
      rw [abs_le]
      constructor <;> linarith
    have err : Has ⟨-10,10,true⟩ (Real.exp (x/512) - horner (x/512) 11 0) := by
      intro _
      have b := horner_error range
      rw [← abs_of_nonneg (show 0 ≤ (2^80:ℝ) by norm_num),← abs_mul, abs_le] at b
      norm_num [unit] at b ⊢
      exact b
    have h₁ := (nested_has (ha.divNat 512 (by decide)) 11 0).add err
    rw [show ((512:ℕ):ℝ) = 512 by norm_num, add_sub_cancel] at h₁
    have h₂ := square_has h₁ 9
    rw [show (2:ℝ)^9*(x/512) = x by ring] at h₂
    exact h₂
  · exact invalid _

theorem Has.sinh {a : B} {x : ℝ} (ha : a.Has x) : a.sinh.Has (Real.sinh x) := by
  rw [Real.sinh_eq]; exact (ha.exp.sub ha.neg.exp).half

theorem Has.cosh {a : B} {x : ℝ} (ha : a.Has x) : a.cosh.Has (Real.cosh x) := by
  rw [Real.cosh_eq]; exact (ha.exp.add ha.neg.exp).half

private theorem byTrial_has {a : B} {x : ℝ} (ha : a.Has x) (hx : 0 < x) (n : ℤ) :
    (byTrial a n).Has (Real.log x) := by
  have s := rat_has n 1000000000000
  have h := tangents hx ((n:ℝ)/(↑(1000000000000:ℤ)))
  have l := (s.add one_has).sub (s.exp.div ha)
  have u := (s.add (ha.div s.exp)).sub one_has
  intro e
  simp only [byTrial,Bool.and_eq_true] at e
  obtain ⟨e1,e2⟩ := e
  exact ⟨(l e1).1.trans (mul_le_mul_of_nonneg_right h.1 unit_pos.le),
    (mul_le_mul_of_nonneg_right h.2 unit_pos.le).trans (u e2).2⟩

theorem Has.log {a : B} {x : ℝ} (ha : a.Has x) : a.log.Has (Real.log x) := by
  rw [B.log]
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : 0 < x*unit := lt_of_lt_of_le (Int.cast_pos.mpr h.2) (ha h.1).1
    exact byTrial_has ha (pos_of_mul_pos_left hp unit_pos.le) _
  · exact invalid _

#print axioms Has.exp
#print axioms Has.log
end Klein.Fix.B
