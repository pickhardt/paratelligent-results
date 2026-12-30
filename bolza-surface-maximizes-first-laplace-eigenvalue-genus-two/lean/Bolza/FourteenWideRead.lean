import FourteenWideRegular
import PeriodColumns

/-! Evaluate a small perturbation at eight times the parameter. Homogeneity
cancels this dilation in each coefficient of the integrated series. -/
namespace Bolza.PC.Wide.Parameters
open Finset MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable (a : Parameters)

def eighth := a.tiny (1/8) (by norm_num [norm_div])

theorem expand (z x : ℂ) :
    a.eighth.poly (8*z) x = a.poly z x := by
  simp only [eighth,tiny,PC.Parameters.poly,poly]
  ring

theorem degree_eighth (h j n : ℕ) :
    a.eighth.degree h j n * (8:ℂ)^n = a.degree h j n := by
  unfold degree PC.Parameters.degree layer
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [sum_mul]
  apply sum_congr rfl
  intro q hq
  have k : p + q + (n-p-q) = n := by
    have := mem_range.mp hp
    have := mem_range.mp hq
    omega
  simp only [contribution,PC.Parameters.contribution,mon,PC.Parameters.mon,eighth,tiny,mul_pow]
  split
  · rw [show (8:ℂ)^n = 8^p * 8^q * 8^(n-p-q) by rw [← pow_add,← pow_add,k]]
    simp only [one_div,inv_pow]
    field_simp
  · simp

def value (j : ℕ) (i : Fin 4) : ℂ :=
  ∫ t in Ioc (0:ℝ) 1, deriv (circles i).x t * ((circles i).x t ^ j) /
    (circles i).moving a.eighth 8 t

def column (j : Fin 2) : PeriodHodge.Cohom := Fixed.readout.symm (a.value j.val)

theorem sum_cycle (γ : Cycle) (j : ℕ)
    (small : ∀ t ∈ Icc (0:ℝ) 1, ‖8 * γ.ratio a.eighth t‖ ≤ 1/2) :
    HasSum (fun n => halfBin n * γ.integral a.eighth j n * 8^n)
      (∫ t in Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / γ.moving a.eighth 8 t) := by
  rw [γ.moving_integral]
  have s := integral_halfBin_at (γ.form_cont j 0)
    (continuousOn_const.mul (γ.ratio_cont a.eighth)) small
  apply s.congr_fun
  intro n
  simp only [mul_pow,Cycle.integral]
  rw [mul_assoc,← integral_mul_const]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  ring

theorem measured (h j : ℕ) (hh : h < 4)
    (small : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ‖8 * (circles i).ratio a.eighth t‖ ≤ 1/2) :
    Cycle.readPeriod circles circles_independent h (a.value j) = a.C h j := by
  have t := Cycle.read_sum circles circles_independent a.eighth h j
    (z:=8) (y:=a.value j) hh (fun i => a.sum_cycle (circles i) j (small i))
  simp_rw [a.degree_eighth] at t
  exact t.tsum_eq.symm

theorem reconstruct (r : SecondKind Fixed.form) (j : Fin 2)
    (small : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ‖8 * (circles i).ratio a.eighth t‖ ≤ 1/2) :
    (Fixed.baseReference r).source.monic.column a.C j = a.column j := by
  refine (Fixed.baseReference r).source.marking.column_eq _ j (a.column j) ?_
  intro h hh
  change a.C h j.val = Cycle.readPeriod circles circles_independent h
    (Fixed.readout (Fixed.readout.symm (a.value j.val)))
  rw [LinearEquiv.apply_symm_apply]
  exact (a.measured h j.val hh small).symm

#print axioms reconstruct
end
end Bolza.PC.Wide.Parameters
