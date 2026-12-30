import RealExact
import RealTangent

/-! Periods of exact forms in the affine coordinate. The unit density
identifies the affine velocity with the frame velocity in `exact_zero`. -/
namespace Bolza.Geo
open PC MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section

theorem exact_period_zero {α : TangentForm} (w : functions)
    (hw : ∀ p, P (abscissa p) ≠ 0 → ∀ v, α p v = LocalX.D p w v) (l : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) = 0 := by
  refine Eq.trans ?_ (exact_zero (fun _ => 1) (fun _ => zero_lt_one) l w)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simpa only [dw, speed, Real.sqrt_one, Complex.ofReal_one, one_mul, div_one] using
    hw _ (visit_regular l t (Set.Ioc_subset_Icc_self ht)) (deriv l.x t)

theorem exact_of_smul {α : TangentForm} {c : ℂ} (hc : c ≠ 0) (w : functions)
    (hw : ∀ p, P (abscissa p) ≠ 0 → ∀ v, (c • α) p v = LocalX.D p w v) :
    ∃ W : functions, ∀ p, P (abscissa p) ≠ 0 → ∀ v, α p v = LocalX.D p W v := by
  refine ⟨c⁻¹ • w, fun p hp v => ?_⟩
  rw [LocalX.D_smul p hp, ContinuousLinearMap.smul_apply, ← hw p hp]
  change α p v = c⁻¹ * (c * α p v)
  rw [inv_mul_cancel_left₀ hc]

#print axioms exact_period_zero
#print axioms exact_of_smul
end
end Bolza.Geo
