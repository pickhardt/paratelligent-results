import PeriodNormPolar
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Inversion of the radial integral on the exterior of the unit disk.
The Jacobian supplies r⁻², and the quartic factor supplies r⁴. -/
namespace Bolza.PeriodNorm
open Real MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

private theorem reciprocal {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖1-point r⁻¹ t‖⁻¹ = r^4 * ‖1-point r t‖⁻¹ := by
  have h : wave t * conj (wave t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
    norm_num
  have step : wave t * conj (1-point r t) = wave t - (r:ℂ)^4 := by
    rw [point,map_sub,map_one,map_mul,map_pow,Complex.conj_ofReal,mul_sub,mul_one,
      mul_left_comm _ ((r:ℂ)^4),h,mul_one]
  have q : ‖(r:ℂ)^4 - wave t‖ = ‖1 - point r t‖ := by
    rw [norm_sub_rev,← step,norm_mul,wave_norm,one_mul,Complex.norm_conj]
  have e : 1 - point r⁻¹ t = ((r:ℂ)^4)⁻¹ * ((r:ℂ)^4 - wave t) := by
    rw [point,Complex.ofReal_inv,inv_pow,mul_sub,inv_mul_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hr.ne'))]
  rw [e,norm_mul,q,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
    mul_inv,inv_inv]

theorem mean_inv {r : ℝ} (hr : 0 < r) : mean r⁻¹ = r^4*mean r := by
  unfold mean
  simp_rw [fourth,reciprocal hr]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

private theorem inv_set :
    (fun r : ℝ => r⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext y
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact (one_lt_inv₀ hr.1).2 hr.2
  · intro hy
    exact ⟨y⁻¹,⟨inv_pos.2 (zero_lt_one.trans hy),inv_lt_one_of_one_lt₀ hy⟩,inv_inv _⟩

private theorem inner :
    IntegrableOn mean (Ioo 0 1) ∧ IntegrableOn (fun r => r^2*mean r) (Ioo (0:ℝ) 1) := by
  have pos : 0 < polar := lt_trans (by norm_num) polar_bounds.1
  rw [polar,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at pos
  have total := Integrable.of_integral_ne_zero pos.ne'
  have m : IntegrableOn mean (Ioo 0 1) := by
    have c : Continuous (fun r : ℝ => (1+r^2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => by dsimp; positivity)
    have b : ∃ C, ∀ x : ℝ, ‖(1+x^2)⁻¹‖ ≤ C := by
      refine ⟨1,fun x => ?_⟩
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have i := total.bdd_mul c.aestronglyMeasurable b
    have e : (fun r : ℝ => (1+r^2)⁻¹ * ((1+r^2)*mean r)) = mean := by
      funext r
      exact inv_mul_cancel_left₀ (by positivity) _
    rw [e] at i
    exact i
  refine ⟨m,?_⟩
  have t : IntegrableOn (fun r => (1+r^2)*mean r) (Ioo 0 1) := total
  refine IntegrableOn.congr_fun (t.sub m) ?_ measurableSet_Ioo
  intro r _
  dsimp
  ring

private theorem outer :
    IntegrableOn mean (Ioi 1) ∧ (∫ r in Ioi (1:ℝ), mean r) =
      ∫ r in Ioo (0:ℝ) 1, r^2 * mean r := by
  have d : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun y => y⁻¹) (-(r^2)⁻¹) (Ioo 0 1) r :=
    fun _ hr => (hasDerivAt_inv hr.1.ne').hasDerivWithinAt
  have inj : InjOn (fun r : ℝ => r⁻¹) (Ioo 0 1) := inv_injective.injOn
  have same : EqOn (fun r : ℝ => |-(r^2)⁻¹| • mean r⁻¹) (fun r => r^2 * mean r) (Ioo 0 1) := by
    intro r hr
    have h := hr.1
    dsimp
    rw [mean_inv h,abs_neg,abs_of_nonneg (by positivity)]
    field_simp
    ring
  rw [← inv_set,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo d inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo d inj]
  exact ⟨inner.2.congr_fun same.symm measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo same⟩

theorem mean_integral : (∫ r in Ioi (0:ℝ), mean r) = S := by
  have h : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.2 (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  have i : IntegrableOn mean (Ioc 0 1) := inner.1.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union h measurableSet_Ioi i outer.1,
    integral_Ioc_eq_integral_Ioo,outer.2,← integral_add inner.1 inner.2,
    ← polar_eq,polar,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp
  ring

theorem mean_integrable : IntegrableOn mean (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [mean_integral]
  exact ne_of_gt (lt_trans (by norm_num) bounds.1)

#print axioms mean_integral
end
end Bolza.PeriodNorm
