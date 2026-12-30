import PeriodLayerBasisData
import PeriodRiseShift
import PeriodSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! From exact differentials to the transported power series.
The two recurrences have separate roles. The first reduces the power of
the denominator. The second works in both directions because the integer
exponent left after that reduction can be negative. -/
namespace Bolza.PC
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def halfBin (n : ℕ) : ℂ := (-1:ℂ)^n * (rise (1/2) n:ℂ) / n.factorial

theorem rise_step (a : ℚ) (n : ℕ) : rise a (n+1) = rise a n * (a+n) := by
  simp only [rise,prod_range_succ]

namespace ClassForms
variable (d : ClassForms)

private theorem base_identity (m : ℤ) :
    (2*(m:ℂ)+1) * (base m:ℂ) = (2*(m:ℂ)+5) * (base (m+4):ℂ) := by
  have ne : (m:ℚ) + 5/2 ≠ 0 := by
    have h : 2*(m:ℚ)+5 ≠ 0 := by exact_mod_cast (show 2*m+5 ≠ 0 by omega)
    intro ht
    apply h
    linarith
  have eq : (2*(m:ℚ)+1) * base m = (2*(m:ℚ)+5) * base (m+4) := by
    rw [base_step,← mul_assoc,show 2*(m:ℚ)+5 = 2*((m:ℚ)+5/2) by ring,
      mul_assoc (2:ℚ),mul_div_cancel₀ _ ne]
    ring
  have r := congrArg (fun z : ℚ => (z:ℂ)) eq
  dsimp at r
  push_cast at r
  exact r

theorem reduce_base (m : ℤ) (h : ℕ) (hh : h < 4) :
    d.A m 0 h = (base m:ℂ) * (if row m = h then 1 else 0) := by
  let f (v : ℤ) := (base v:ℂ) * (if row v = h then 1 else 0)
  have step (v : ℤ) : d.A v 0 h = f v ↔ d.A (v+4) 0 h = f (v+4) := by
    have nonzero : 2*(v:ℂ)+1 ≠ 0 := by exact_mod_cast (show 2*v+1 ≠ 0 by omega)
    have nonzero' : 2*(v:ℂ)+5 ≠ 0 := by exact_mod_cast (show 2*v+5 ≠ 0 by omega)
    have t : (2*(v:ℂ)+1) * f v = (2*(v:ℂ)+5) * f (v+4) := by
      unfold f
      rw [← mul_assoc, ← mul_assoc, base_identity,
        show row (v+4) = row v by unfold row; omega]
    rw [← mul_right_inj' nonzero, d.advance, t, mul_right_inj' nonzero']
  have all (i : ℕ) (hi : i < 4) (z : ℤ) :
      d.A ((i:ℤ)+4*z) 0 h = f ((i:ℤ)+4*z) := by
    induction z with
    | hz =>
      simp only [mul_zero,add_zero,d.unit i h hi hh,f,base_small i hi,
        show row (i:ℤ) = i by unfold row; omega,Rat.cast_one,one_mul,eq_comm]
    | hp k ih =>
      rw [show (i:ℤ)+4*((k:ℤ)+1) = (i:ℤ)+4*k+4 by ring]
      exact (step _).mp ih
    | hn k ih =>
      apply (step _).mpr
      rw [show (i:ℤ)+4*(-(k:ℤ)-1)+4 = (i:ℤ)+4*(-(k:ℤ)) by ring]
      exact ih
  have e := all (row m) (by unfold row; omega) (m/4)
  rw [show (row m:ℤ)+4*(m/4) = m by unfold row; omega] at e
  exact e

/-- The binomial factor cancels the denominator of each reduction. -/
theorem reduce_rise (m : ℤ) (n h : ℕ) :
    (-1:ℂ)^n * (rise (1/2) n:ℂ) * d.A (m+n) n h =
      (rise ((3-2*(m:ℚ))/8) n:ℂ) * d.A m 0 h := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    have rel := d.reduce (m+(n+1:ℕ)) n h
    rw [show m+((n+1:ℕ):ℤ)-1 = m+n by omega] at rel
    push_cast at rel
    rw [rise_step,rise_step,pow_succ]
    push_cast
    calc
      _ = (((3-2*(m:ℂ))/8)+n) *
          ((-1:ℂ)^n * (rise (1/2) n:ℂ) * d.A (m+n) n h) := by
        linear_combination ((-1:ℂ)^n * (rise (1/2) n:ℂ) / 4) * rel
      _ = _ := by rw [ih]; ring

/-- The coefficient obtained by expanding (1+z) to exponent −1/2
and then applying the multinomial theorem to the perturbing polynomial. -/
def rawDegree (a : Parameters) (h j n : ℕ) : ℂ :=
  halfBin n * layer (fun p q r => (n.factorial:ℂ) /
    ((p.factorial:ℂ)*q.factorial*r.factorial) * a.mon p q r *
      d.A ((j:ℤ) + 3*p + 2*q) n h) n

theorem monomial (a : Parameters) (h j p q r n : ℕ)
    (hh : h < 4) (hn : p+q+r=n) :
    halfBin n * ((n.factorial:ℂ) / ((p.factorial:ℂ)*q.factorial*r.factorial) *
      a.mon p q r * d.A ((j:ℤ)+3*p+2*q) n h) =
    a.contribution h j p q r := by
  let m := idx j p q r
  have he : (j:ℤ)+3*p+2*q = m+n := by unfold m idx; omega
  have fn : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [he,halfBin,← mul_assoc,← mul_assoc,div_mul_div_cancel₀ fn]
  rw [show ∀ (w y z v : ℂ), w / y * z * v = w * v / y * z by intros; ring,
    d.reduce_rise, d.reduce_base _ h hh]
  unfold Parameters.contribution coeff
  rw [hn]
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
  change _ = if row m = h then
    (rise ((3-2*(m:ℚ))/8) n:ℂ) * (base m:ℂ) /
        ((p.factorial:ℂ)*q.factorial*r.factorial) * a.mon p q r else 0
  split <;> simp

theorem degree (a : Parameters) (h j n : ℕ) (hh : h < 4) :
    d.rawDegree a h j n = a.degree h j n := by
  unfold rawDegree Parameters.degree layer
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  apply d.monomial a _ _ _ _ _ _ hh
  have := mem_range.mp hp
  have := mem_range.mp hq
  omega

#print axioms reduce_base
#print axioms reduce_rise
#print axioms degree
end ClassForms
end
end Bolza.PC
