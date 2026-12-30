import NineteenTiles

/-! # Null sets and the triangular chart

The hyperbolic factor is positive on the triangle. The Euclidean
Jacobian is positive away from the collapsed edge. This allows
almost-everywhere identities of representatives on the surface
to be used in the iterated integral on the unit square. -/
namespace Bolza.Triangle
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2900000
variable {p q : ℝ}

theorem triangle_meas (p q : ℝ) : MeasurableSet (triangle p q) := by
  unfold triangle radiusSq
  simp only [setOf_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | apply measurableSet_le
  all_goals fun_prop

theorem Admissible.lift_ae (a : Admissible p q) {f : Plane → Prop} (h : ∀ᵐ z ∂area p q, f z) :
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), ∀ᵐ y ∂volume.restrict (Icc (0:ℝ) 1),
      f (chart p q (x,y)) := by
  have e : ∀ᵐ z ∂volume.restrict (triangle p q), f z := by
    filter_upwards [(ae_withDensity_iff weight_meas).mp h, ae_restrict_mem (triangle_meas p q)] with z hz zt
    apply hz
    have pos := sub_pos.mpr zt.2.2.2.1
    exact (ENNReal.ofReal_pos.mpr (by unfold weight; positivity)).ne'
  have m : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Icc
  have d : ∀ x ∈ rect, HasFDerivWithinAt (chart p q) (fderiv ℝ (chart p q) x) rect x :=
    fun x _ => (derivative p q x).1.hasFDerivAt.hasFDerivWithinAt
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have cp : Continuous (chart p q) := continuous_iff_continuousAt.mpr
    fun x => (derivative p q x).1.continuousAt
  rw [← a.image,← map_withDensity_abs_det_fderiv_eq_addHaar volume m d a.inj cp.measurable] at e
  have j := ae_of_ae_map cp.measurable.aemeasurable e
  simp only [(derivative p q _).2] at j
  have mj : Measurable (fun x => ENNReal.ofReal |jac p q x|) := by
    unfold jac
    fun_prop
  have k : ∀ᵐ z ∂volume.restrict rect, f (chart p q z) := by
    filter_upwards [(ae_withDensity_iff mj).mp j,ae_restrict_mem m] with x hx xm
    exact hx (ENNReal.ofReal_pos.mpr (abs_pos.mpr (a.jac_pos xm).ne')).ne'
  rw [rect,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,restrict_Ioc_eq_restrict_Icc] at k
  exact Measure.ae_ae_of_ae_prod k

#print axioms Admissible.lift_ae
end
end Bolza.Triangle

namespace Bolza.Quasi.Lens.TriangleCover
open MeasureTheory
attribute [local instance] Model.meas Model.finite
variable {m : Model} {p q : ℝ}

theorem ae (a : TriangleCover m p q) (k : Fin 96) {P : m.X → Prop} (h : ∀ᵐ z ∂m.μ, P z) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1),
      P (a.tiles.atPoint k x y) := by
  apply a.valid.lift_ae (f := fun z => P (a.chart k z))
  apply ae_of_ae_map (a.maps k).measurable.aemeasurable
  rw [(a.maps k).map_eq]
  exact ae_restrict_of_ae h

#print axioms ae
end Bolza.Quasi.Lens.TriangleCover
