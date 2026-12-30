import TwentyAreaAngle
import TwentyAreaRadial

/-! # Hyperbolic area of the circular triangle

Use the triangular disk substitution, reverse the two integrations,
and integrate first along the radius. The arc parameter then leaves
the derivative of twice an arctangent. -/
namespace Bolza.Triangle
open MeasureTheory Real Set
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

private def R (v : ℝ) := (P^2+(Q*v)^2)/(1+P^2*(Q*v)^2)
private def C (v : ℝ) := Q*P*(1-P^2)*(1-(Q*v)^2)/(1+P^2*(Q*v)^2)^2

private theorem radial (r v : ℝ) : radiusSq (chart P Q (r,v)) = r^2 * R v := by
  simp [radiusSq,chart,R]
  field_simp
  ring

private theorem bounds {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : R v ∈ Ico (0:ℝ) 1 := by
  have n := mul_nonneg valid.q0.le hv.1
  have l := (mul_le_of_le_one_right valid.q0.le hv.2).trans_lt valid.q1
  have h : 0 < 1-(Q*v)^2 := by nlinarith
  have i : 0 < 1-P^2 := by nlinarith [valid.p0,valid.p1]
  unfold R
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  linarith only [mul_pos h i]

private theorem reduce {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    2*C v / (1-R v) = 2*(P*Q)/(1+((P*Q)*v)^2) := by
  have h := sub_pos.mpr (bounds hv).2
  rw [div_eq_div_iff h.ne' (by positivity)]
  unfold C R
  field_simp
  ring

private theorem weight_cont : ContinuousOn weight (chart P Q '' square) := by
  refine continuousOn_const.div (by unfold radiusSq; fun_prop) ?_
  rintro _ ⟨⟨r,v⟩,⟨hr,hv⟩,rfl⟩
  have h := bounds hv
  have l : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  have e := lt_of_le_of_lt (mul_le_of_le_one_left h.1 l) h.2
  rw [radial]
  exact pow_ne_zero _ (sub_pos.mpr e).ne'

private theorem swap :
    (∫ r in Icc (0:ℝ) 1, ∫ v in Icc (0:ℝ) 1,
      jac P Q (r,v) * weight (chart P Q (r,v))) =
    (∫ v in Icc (0:ℝ) 1, ∫ r in Icc (0:ℝ) 1,
      jac P Q (r,v) * weight (chart P Q (r,v))) := by
  have cj : Continuous (jac P Q) := by
    unfold jac
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have cp : Continuous (chart P Q) :=
    continuous_iff_continuousAt.mpr fun x => (derivative P Q x).1.continuousAt
  have c : ContinuousOn (fun x => jac P Q x * weight (chart P Q x)) square :=
    cj.continuousOn.mul (weight_cont.comp cp.continuousOn (mapsTo_image _ _))
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem area_total : (area P Q).real Set.univ = π / 24 := by
  have h : (area P Q).real Set.univ = ∫ z in triangle P Q, weight z := by
    rw [Measure.real,area,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall weight_nonneg)
      ((show Measurable weight by unfold weight radiusSq; fun_prop).aestronglyMeasurable)
  rw [h, ← valid.image, valid.substitution _ weight_cont, swap, ← area_angle, ← area_outer]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [← reduce hv, ← area_radial (C v) (R v) (bounds hv)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  simp only [weight,radial,jac,C]
  ring

#print axioms area_total
end
end Bolza.Triangle
