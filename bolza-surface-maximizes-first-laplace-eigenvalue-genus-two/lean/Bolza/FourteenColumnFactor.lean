import FourteenColumnSeries

/-! The circular logarithmic mean off the radius of a zero.
At an exceptional radius the radial integral is unchanged by deleting
the entire circle. This avoids singular pointwise calculations. -/
namespace Bolza.Column
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1400000

theorem circumference : circleMeasure.real univ = 2 * π := by
  rw [measureReal_def,circleMeasure,Measure.restrict_apply_univ,Real.volume_Ioc,
      sub_zero,ENNReal.toReal_ofReal (by positivity)]

theorem integrable_circle {f : ℝ → ℝ} (h : Continuous f) :
    Integrable f circleMeasure := h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem linear_ne {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) (t : ℝ) :
    a + b * arc 1 t ≠ 0 := by
  intro e
  have k := congrArg norm (eq_neg_of_add_eq_zero_left e)
  rw [norm_neg,norm_mul,unit_arc,mul_one] at k
  exact h k

theorem linear_int {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) :
    Integrable (fun t => Real.log ‖a+b*arc 1 t‖) circleMeasure := by
  apply integrable_circle
  exact (show Continuous (fun t => a + b*arc 1 t) by unfold arc; fun_prop).norm.log
    fun t => norm_ne_zero_iff.mpr (linear_ne h t)

private theorem translate {a : ℂ} (ha : ‖a‖ < 1) (k : ℤ) (hk : k ≠ 0) (L : ℝ) :
    (∫ t, L + Real.log ‖1 - a*arc k t‖ ∂circleMeasure) = 2*π*L := by
  have d : Continuous (fun t => 1 - a*arc k t) := by unfold arc; fun_prop
  have e (t : ℝ) : ‖1 - a*arc k t‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro r
    have q := congrArg norm (sub_eq_zero.mp r)
    rw [norm_one,norm_mul,unit_arc,mul_one] at q
    exact ha.ne q.symm
  rw [integral_add (integrable_circle continuous_const) (integrable_circle (d.norm.log e)),
    integral_const,circumference,log_wave ha k hk,add_zero,smul_eq_mul]

theorem linear_mean {a b : ℂ} (h : ‖a‖ ≠ ‖b‖) :
    (∫ t, Real.log ‖a+b*arc 1 t‖ ∂circleMeasure) =
      2*π*Real.log (max ‖a‖ ‖b‖) := by
  rcases lt_or_gt_of_ne h with x|x
  · have hp := (norm_nonneg a).trans_lt x
    have hn := norm_pos_iff.mp hp
    have u : ‖-a/b‖ < 1 := by rwa [norm_div,norm_neg,div_lt_one hp]
    rw [max_eq_right x.le,← translate u (-1) (by decide)]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have prod : arc 1 t * arc (-1) t = 1 := by
        rw [arc,arc,← Complex.exp_add]
        simp
      have e : a+b*arc 1 t = (b*arc 1 t)*(1-(-a/b)*arc (-1) t) := by
        rw [neg_div,neg_mul,sub_neg_eq_add,mul_add,mul_one,
          show b*arc 1 t*(a/b*arc (-1) t) = a*(arc 1 t*arc (-1) t) by field_simp; ring,
          prod,mul_one,add_comm]
      have nz := linear_ne h t
      rw [e] at nz
      dsimp only
      rw [e,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul nz))
        (norm_ne_zero_iff.mpr (right_ne_zero_of_mul nz)),norm_mul,unit_arc,mul_one]
  · have hp := (norm_nonneg b).trans_lt x
    have hn := norm_pos_iff.mp hp
    have u : ‖-b/a‖ < 1 := by rwa [norm_div,norm_neg,div_lt_one hp]
    rw [max_eq_left x.le,← translate u 1 (by decide)]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      have e : a+b*arc 1 t = a*(1-(-b/a)*arc 1 t) := by field_simp
      have nz := linear_ne h t
      rw [e] at nz
      dsimp only
      rw [e,norm_mul,Real.log_mul hp.ne' (norm_ne_zero_iff.mpr (right_ne_zero_of_mul nz))]

#print axioms linear_mean
end
end Bolza.Column
