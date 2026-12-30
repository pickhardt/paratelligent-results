import PeriodNormExterior
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-! The reference integral in the x-plane. The substitution
x = r exp(iθ) cancels the norm of the factor x in x⁵-x. Only the
single radius r=1 meets the remaining branch points. -/
namespace Bolza.PeriodNorm
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000

def polarDensity (p : ℝ × ℝ) := ‖1 - polarPoint p.1 p.2 ^ 4‖⁻¹

private theorem shifted (r t : ℝ) : polarDensity (r,t+π) = polarDensity (r,t) := by
  have e : polarPoint r (t+π) = -polarPoint r t := by
    unfold polarPoint
    rw [Complex.ofReal_add,add_mul,Complex.exp_add_pi_mul_I,mul_neg]
  simp only [polarDensity,e]
  ring_nf

private theorem angle (r : ℝ) :
    (∫ t in Ioo (-π) π, polarDensity (r,t)) = 2*π*mean r := by
  have hp : 0 < π := Real.pi_pos
  have h := intervalIntegral.integral_comp_add_right (a:= -π) (b:=π)
    (fun t => polarDensity (r,t)) π
  simp_rw [shifted,neg_add_cancel,← two_mul π] at h
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -π ≤ π),
    h,mean,mul_div_cancel₀ _ (by positivity)]
  rfl

private theorem slice_integrable {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) :
    IntegrableOn (fun t => polarDensity (r,t)) (Ioo (-π) π) := by
  have ne (t : ℝ) : ‖1-polarPoint r t ^ 4‖ ≠ 0 := by
    rw [fourth]
    apply norm_ne_zero_iff.mpr
    intro h
    have h4 : (1:ℝ) = r^4 := by
      rw [← point_norm hr.le t,← sub_eq_zero.mp h,norm_one]
    rcases lt_or_gt_of_ne hne with a|a
    · exact (pow_lt_one₀ hr.le a (show 4 ≠ 0 by decide)).ne h4.symm
    · exact (one_lt_pow₀ a (show 4 ≠ 0 by decide)).ne h4
  have c : Continuous (fun t => polarDensity (r,t)) := by
    exact (show Continuous (fun t => ‖1 - polarPoint r t ^ 4‖) by
      unfold polarPoint; fun_prop).inv₀ ne
  exact (integrableOn_Icc_iff_integrableOn_Ioo).mp c.integrableOn_Icc

private theorem fubini (w : ℝ → ℝ) (hw : Continuous w) (hn : ∀ r, 0 ≤ w r)
    (hi : IntegrableOn (fun r => w r * mean r) (Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ => w p.1 * polarDensity p) (Ioi 0 ×ˢ Ioo (-π) π)
    ((volume : Measure ℝ).prod volume) := by
  rw [IntegrableOn,← Measure.prod_restrict]
  have m : Measurable polarDensity :=
    (show Continuous (fun p : ℝ × ℝ => ‖1 - polarPoint p.1 p.2 ^ 4‖) by
      unfold polarPoint; fun_prop).measurable.inv
  have mw : Measurable (fun p : ℝ × ℝ => w p.1 * polarDensity p) :=
    (hw.measurable.comp measurable_fst).mul m
  refine (integrable_prod_iff mw.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · have nr : ∀ᵐ r : ℝ, r ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae nr] with r hr hn
    exact (slice_integrable hr hn).const_mul (w r)
  · have nn (r t : ℝ) : ‖w r * polarDensity (r,t)‖ = w r * polarDensity (r,t) :=
      Real.norm_of_nonneg (mul_nonneg (hn r) (by unfold polarDensity; positivity))
    simp_rw [nn,integral_const_mul,angle,mul_left_comm (w _) (2*π)]
    exact hi.const_mul _

def reference (x : ℂ) := ‖x^5-x‖⁻¹

private theorem cancel (p : ℝ × ℝ) (hp : p.1 ∈ Ioi (0:ℝ)) :
    p.1 • reference (Complex.polarCoord.symm p) = polarDensity p := by
  have hr : 0 < p.1 := hp
  have e : Complex.polarCoord.symm p = polarPoint p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply,polarPoint,Complex.exp_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
  have norm : ‖polarPoint p.1 p.2‖ = p.1 := by
    rw [← e,Complex.norm_polarCoord_symm,abs_of_pos hr]
  have fac (x : ℂ) : x^5 - x = x * (x^4-1) := by ring
  rw [reference,e,fac,norm_mul,norm,norm_sub_rev,mul_inv,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  rfl

theorem plane_weight (w : ℝ → ℝ) (hw : Continuous w) (hn : ∀ r, 0 ≤ w r)
    (h : (∫ r in Ioi (0:ℝ), w r * mean r) = S) :
    (∫ x : ℂ, w ‖x‖ * reference x) = 2*π*S := by
  have i : IntegrableOn (fun r => w r * mean r) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [h]
    exact ne_of_gt (lt_trans (by norm_num) bounds.1)
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 • (w ‖Complex.polarCoord.symm p‖ *
    reference (Complex.polarCoord.symm p))) = _
  calc
    _ = ∫ p in Ioi 0 ×ˢ Ioo (-π) π, w p.1 * polarDensity p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change p.1 • (w ‖Complex.polarCoord.symm p‖ * reference (Complex.polarCoord.symm p)) = w p.1 * polarDensity p
      rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < p.1 from hp.1),
        ← cancel p hp.1,smul_eq_mul,smul_eq_mul,mul_left_comm]
    _ = _ := by
      rw [Measure.volume_eq_prod ℝ ℝ,setIntegral_prod _ (fubini w hw hn i)]
      simp_rw [integral_const_mul,angle,mul_left_comm (w _) (2*π)]
      rw [integral_const_mul,h]

theorem plane : (∫ x : ℂ, reference x) = 2*π*S := by
  simpa only [one_mul] using plane_weight (fun _ => 1) continuous_const
    (fun _ => zero_le_one) (by simpa only [one_mul] using mean_integral)

def normOnPlane : ℝ := (∫ x : ℂ, ‖x^5-x‖⁻¹)/(2*π)

theorem normOnPlane_eq : normOnPlane = S := by
  change (∫ x : ℂ, reference x)/(2*π) = S
  rw [plane,mul_div_cancel_left₀ _ (by positivity)]

theorem reference_integrable : Integrable reference := by
  apply Integrable.of_integral_ne_zero
  rw [plane]
  have h : 0 < S := lt_trans (by norm_num) bounds.1
  positivity

theorem normOnPlane_bounds : 1.4281252 < normOnPlane ∧ normOnPlane < 1.4281254 := by
  rw [normOnPlane_eq]
  exact bounds

#print axioms normOnPlane_eq
#print axioms normOnPlane_bounds
end
end Bolza.PeriodNorm
