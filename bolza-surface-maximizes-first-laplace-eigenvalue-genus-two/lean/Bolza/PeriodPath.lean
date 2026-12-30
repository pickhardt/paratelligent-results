import PeriodRiseCycles
import PeriodLayerBasis
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-! Expand a power of the perturbation on an actual lifted path.
The resulting integrals are precisely the periods of the second-kind
forms whose primitives give the reduction identities. -/
namespace Bolza.PC
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

def multi (n p q r : ℕ) : ℂ :=
  (n.factorial:ℂ) / ((p.factorial:ℂ)*q.factorial*r.factorial)

private theorem multinomial (n : ℕ) (b c e : ℂ) :
    (b + (c + e))^n = layer (fun p q r => multi n p q r * (b^p*c^q*e^r)) n := by
  unfold layer
  rw [add_pow b]
  apply sum_congr rfl
  intro p hp
  rw [add_pow c,mul_sum,sum_mul]
  apply sum_congr rfl
  intro q hq
  have f (i : ℕ) : (i.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have u : (n.choose p : ℂ) * ((n-p).choose q : ℂ) = multi n p q (n-p-q) := by
    unfold multi
    rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hp)),
      Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hq))]
    field_simp [f]
    ring
  dsimp only
  rw [← u]
  ring

namespace Cycle
variable (γ : Cycle) (a : Parameters)
def ratio (t : ℝ) :=
  (a.b * γ.x t^3 + (a.c * γ.x t^2 + a.e)) / γ.y t^2

theorem ratio_cont : ContinuousOn (γ.ratio a) (Set.Icc (0:ℝ) 1) :=
  ((continuousOn_const.mul (γ.x_cont.pow 3)).add
    ((continuousOn_const.mul (γ.x_cont.pow 2)).add continuousOn_const)).div
      (γ.y_cont.pow 2) fun t ht => pow_ne_zero _ (γ.y_ne t ht)

private theorem distribute (p q n : ℕ) (t : ℝ) (m j : ℕ) :
    γ.form j 0 t * (γ.y t ^ 2)⁻¹ ^ n *
      (multi n p q m * ((a.b * γ.x t^3)^p * (a.c * γ.x t^2)^q * a.e^m)) =
    multi n p q m * a.mon p q m *
      γ.form ((j:ℤ)+3*p+2*q) n t := by
  rw [show (j:ℤ)+3*p+2*q = ↑(j+3*p+2*q:ℕ) by push_cast; rfl]
  simp only [form,alpha,Parameters.mon,zpow_natCast,zpow_neg,Int.natCast_zero,
    mul_zero,zero_add,zpow_one,show 2*(n:ℤ)+1 = ↑(2*n+1:ℕ) by push_cast; rfl]
  simp only [pow_add,pow_mul,mul_pow,pow_one,mul_inv_rev,inv_pow]
  ring

theorem ratio_pow (j n : ℕ) (t : ℝ) :
    γ.form j 0 t * γ.ratio a t ^ n =
      layer (fun p q r => multi n p q r * a.mon p q r *
        γ.form ((j:ℤ)+3*p+2*q) n t) n := by
  rw [ratio,div_eq_mul_inv,mul_pow,mul_comm (_ ^ n) ((_⁻¹)^n),← mul_assoc,multinomial]
  unfold layer
  rw [mul_sum]
  refine sum_congr rfl (fun p _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun q _ => γ.distribute a p q n t _ j

def integral (j n : ℕ) := ∫ t in Set.Ioc (0:ℝ) 1, γ.form j 0 t * γ.ratio a t ^ n

theorem integral_eq (j n : ℕ) :
    γ.integral a j n = layer (fun p q r => multi n p q r * a.mon p q r *
      γ.period ((j:ℤ)+3*p+2*q) n) n := by
  have inte (p q r : ℕ) : IntegrableOn
      (fun t => multi n p q r * a.mon p q r * γ.form ((j:ℤ)+3*p+2*q) n t)
      (Set.Ioc (0:ℝ) 1) volume :=
    ((γ.form_int _ _).1).const_mul _
  unfold integral
  simp only [γ.ratio_pow,layer]
  rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ fun q _ => inte p q _)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finset_sum _ (fun q _ => inte p q _)]
  exact sum_congr rfl fun q _ => integral_const_mul _ _

#print axioms integral_eq
end Cycle
end
end Bolza.PC
