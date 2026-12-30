import PeriodGraphResidue
import PeriodNormRoot
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Actual Laurent expansions in the punctured chart at infinity.
Here the branch of the square root is fixed by the convergent series
with constant term one. The coefficient of a monic differential
includes the derivative of the chart map. -/
namespace Bolza.PC.Infinity
open Bolza.PeriodNorm
noncomputable section
set_option maxHeartbeats 1800000

def x (t : ℂ) := t ^ (-2:ℤ)
def kernel (t : ℂ) := ∑' n, kernelTerm (t^8) n
def y (t : ℂ) := (t^5 * kernel t)⁻¹

variable {t : ℂ}

theorem small (ht : ‖t‖ < 1) : ‖t^8‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) ht (by decide)

theorem kernel_sq (ht : ‖t‖ < 1) : (kernel t)^2 = (1-t^8)⁻¹ :=
  root_square (small ht)

theorem nonzero (ht : ‖t‖ < 1) (h : t ≠ 0) : y t ≠ 0 := by
  have u : 1-t^8 ≠ 0 := by
    intro e
    have a := small ht
    rw [← sub_eq_zero.mp e,norm_one] at a
    exact (lt_irrefl _) a
  have k : kernel t ≠ 0 := by
    intro e
    have a := kernel_sq ht
    rw [e,zero_pow (by decide)] at a
    exact inv_ne_zero u a.symm
  exact inv_ne_zero (mul_ne_zero (pow_ne_zero _ h) k)

theorem curve (ht : ‖t‖ < 1) (h : t ≠ 0) : (y t)^2 = (x t)^5 - x t := by
  rw [y,inv_pow,mul_pow,kernel_sq ht,mul_inv_rev,inv_inv]
  simp only [x,zpow_neg,zpow_ofNat]
  field_simp
  ring

theorem derivative (h : t ≠ 0) : deriv x t = -2 * t ^ (-3:ℤ) := by
  change deriv (fun u : ℂ => u ^ (-2:ℤ)) t = _
  rw [(hasDerivAt_zpow (-2:ℤ) t (Or.inl h)).deriv]
  norm_num

theorem pullback (h : t ≠ 0) (i : ℕ) :
    (x t)^i * deriv x t / y t = -2 * t^(2-2*(i:ℤ)) * kernel t := by
  have e : (x t)^i * t ^ (-3:ℤ) * t^5 = t^(2-2*(i:ℤ)) := by
    rw [show 2-2*(i:ℤ) = (-2:ℤ)*i + (-3) + 5 by ring,
      zpow_add₀ h,zpow_add₀ h,zpow_mul,zpow_natCast]
    simp only [x,zpow_ofNat]
  rw [derivative h,y,div_inv_eq_mul,← e]
  ring

def Expanded (i : ℕ) : Prop :=
  ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
    HasSum (fun n => atInfinity n * t ^ powerAt i n) ((x t)^i * deriv x t / y t)

theorem expansion (i : ℕ) : Expanded i := by
  intro t ht h
  have hk : HasSum (kernelTerm (t^8)) (kernel t) :=
    (kernel_summable (small ht)).of_norm.hasSum
  have e : (fun n => atInfinity n * t ^ powerAt i n) =
      fun n => -2 * t^(2-2*(i:ℤ)) * kernelTerm (t^8) n := by
    funext n
    rw [powerAt,zpow_add₀ h,zpow_mul,zpow_natCast]
    simp only [kernelTerm,a,atInfinity,zpow_ofNat]
    push_cast
    ring
  rw [e,pullback h]
  exact hk.mul_left _

#print axioms expansion
#print axioms curve
end
end Bolza.PC.Infinity
