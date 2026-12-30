import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! The circular logarithmic mean of a linear factor, away from
the single radius meeting its zero. Expand the smaller term relative
to the larger, with angular frequency 1 or -1. -/
namespace Bolza.Column
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1500000

def arc (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ)*((t:ℂ)*Complex.I))
theorem unit_arc (k : ℤ) (t : ℝ) : ‖arc k t‖ = 1 := by
  have h : (k:ℂ) * ((t:ℂ)*Complex.I) = ((k*t:ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [arc,h,Complex.norm_exp_ofReal_mul_I]

private theorem wave_sum {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0:ℝ)..2*π, -Complex.log (1 - a*arc k t)) = 0 := by
  have s : HasSum (fun n : ℕ => ∫ t in (0:ℝ)..2*π, (a * arc k t)^n / (n:ℂ))
      (∫ t in (0:ℝ)..2*π, -Complex.log (1 - a*arc k t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=fun (n : ℕ) t => (a * arc k t)^n/(n:ℂ)) (fun n _ => ‖a‖^n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (show Continuous (fun t => (a * arc k t)^n/(n:ℂ)) by unfold arc; fun_prop).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t _ => ?_
      rw [norm_div,norm_pow,norm_mul,unit_arc,mul_one,Complex.norm_natCast]
      by_cases e : n = 0
      · simp [e]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)
    · exact ae_of_all _ fun _ _ => summable_geometric_of_lt_one (norm_nonneg _) ha
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t _ => Complex.hasSum_taylorSeries_neg_log
        (by rw [norm_mul,unit_arc,mul_one]; exact ha)
  rw [← s.tsum_eq]
  rw [← tsum_zero (β := ℕ) (α := ℂ)]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  let l := (n:ℤ)*k
  have ne : l ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hk
  have turn (t : ℝ) : (a * arc k t)^n / (n:ℂ) = (a^n / (n:ℂ)) * Complex.exp ((l*Complex.I)*t) := by
    rw [arc,mul_pow,← Complex.exp_nat_mul]
    unfold l
    push_cast
    ring_nf
  have endpt : Complex.exp ((l*Complex.I)*((2*π:ℝ):ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I l using 2
    push_cast
    ring
  simp_rw [turn]
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex
    (mul_ne_zero (Int.cast_ne_zero.mpr ne) Complex.I_ne_zero),endpt]
  simp

def circleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2*π))

theorem log_wave {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) (hk : k ≠ 0) :
    (∫ t, Real.log ‖1 - a*arc k t‖ ∂circleMeasure) = 0 := by
  have c : Continuous (fun t => 1 - a*arc k t) := by unfold arc; fun_prop
  have h : Continuous (fun t => Complex.log (1 - a*arc k t)) := by
    apply c.clog
    intro t
    left
    simp only [Complex.sub_re,Complex.one_re,sub_pos]
    exact (Complex.re_le_norm _).trans_lt (by rw [norm_mul,unit_arc,mul_one]; exact ha)
  have hin : Integrable (fun t => Complex.log (1 - a*arc k t)) circleMeasure :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have s := wave_sum ha k hk
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π), integral_neg, neg_eq_zero] at s
  have r := integral_re hin
  change (∫ t, Complex.log (1 - a*arc k t) ∂circleMeasure) = 0 at s
  rw [s,map_zero] at r
  simpa only [RCLike.re_eq_complex_re, Complex.log_re] using r

#print axioms log_wave
end
end Bolza.Column
