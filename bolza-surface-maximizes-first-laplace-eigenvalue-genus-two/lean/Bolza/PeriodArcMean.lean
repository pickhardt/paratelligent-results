import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two geometric series on the circle have only their constant
mode in common. We integrate them by a uniform geometric majorant. -/
namespace Bolza.PC.RoundPath
open Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

private def v (a : ℂ) (k : ℤ) (t : ℝ) :=
  a * Complex.exp ((k:ℂ) * ((t:ℂ)*Complex.I))

private theorem nv (a : ℂ) (k : ℤ) (t : ℝ) : ‖v a k t‖ = ‖a‖ := by
  have h : (k:ℂ) * ((t:ℂ)*Complex.I) = ((k*t:ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [v,norm_mul,h,Complex.norm_exp_ofReal_mul_I,mul_one]

private theorem int_v {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) :
    IntervalIntegrable (fun t => (1 - v a k t)⁻¹) volume 0 (2*π) := by
  have c : Continuous (fun t => 1 - v a k t) := by unfold v; fun_prop
  refine (c.inv₀ ?_).intervalIntegrable _ _
  intro t h
  have h1 := nv a k t
  rw [← sub_eq_zero.mp h,norm_one] at h1
  exact ha.ne h1.symm

private theorem mean_v {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (0:ℝ)..2*π, (1 - v a k t)⁻¹) = ((2*π:ℝ):ℂ) := by
  have s : HasSum (fun n : ℕ => ∫ t in (0:ℝ)..2*π, (v a k t)^n)
      (∫ t in (0:ℝ)..2*π, (1 - v a k t)⁻¹) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=fun n t => (v a k t)^n) (fun n _ => ‖a‖^n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (show Continuous (fun t => (v a k t)^n) by unfold v; fun_prop).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun t _ => by rw [norm_pow,nv]
    · exact ae_of_all _ fun _ _ => summable_geometric_of_lt_one (norm_nonneg _) ha
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t _ => hasSum_geometric_of_norm_lt_one (by rw [nv]; exact ha)
  rw [← s.tsum_eq,tsum_eq_single 0]
  · simp [Complex.real_smul]
  · intro n hn
    let l := (n:ℤ)*k
    have ne : l ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hk
    have turn (t : ℝ) : (v a k t)^n = a^n * Complex.exp ((l*Complex.I)*t) := by
      rw [v,mul_pow,← Complex.exp_nat_mul]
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

theorem arc_mean {a : ℂ} (ha : ‖a‖ < 1) :
    (∫ t in (0:ℝ)..2*Real.pi, ((1-a*Complex.exp ((t:ℂ)*Complex.I))⁻¹ +
      (1-a*Complex.exp (-((t:ℂ)*Complex.I)))⁻¹ - 1)) = ((2 * Real.pi : ℝ):ℂ) := by
  have eq : (∫ t in (0:ℝ)..2*π, ((1-v a 1 t)⁻¹ + (1-v a (-1) t)⁻¹ - 1)) =
      ((2*π:ℝ):ℂ) := by
    rw [intervalIntegral.integral_sub ((int_v ha 1).add (int_v ha (-1))) intervalIntegrable_const,
      intervalIntegral.integral_add (int_v ha 1) (int_v ha (-1)),mean_v ha 1 (by decide),
      mean_v ha (-1) (by decide)]
    simp [Complex.real_smul]
  simpa only [v,Int.cast_neg,Int.cast_one,neg_mul,one_mul] using eq

#print axioms arc_mean
end
end Bolza.PC.RoundPath
