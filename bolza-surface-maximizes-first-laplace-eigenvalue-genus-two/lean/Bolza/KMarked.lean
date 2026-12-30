import KMarkedGerm
import KRegular
import KCurvature
import GAtlas
import JDivergePos
import IChartProjection

/-! # Marked disk coordinates on equivalent algebraic models

First construct only the smooth forward germ. Its almost-everywhere
differential is read in the ordinary abscissas. A local isothermal
coordinate gives the inverse germ, and then the curvature law applies.
-/
namespace Bolza.Geo.MarkedDisk
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Filter Topology Crossing
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 26000

variable {B : Uniformized Quintic.base.moduli} {x : Moduli} {T : Uniformized x}
    (j : B.Y.Curve ≃ₜ Quintic.base.Curve)
    (src : Forward Quintic.base (transported j.symm B.cover))
    {P : Quintic} (φ : Quintic.base.Curve ≃ₜ P.Curve)
    (η : P.Curve ≃ₜ T.Y.Curve) (tgt : Forward P (transported η T.cover))

include src tgt in
theorem forward (h : SmoothMap P φ) :
    Nonempty (ForwardCharts B.cover (transported ((j.trans φ).trans η) T.cover)) := by
  have s := transported_centered j.symm B.cover B.centered
  have t := transported_centered η T.cover T.centered
  choose F origin smooth push using fun y => Forward.smooth_map s src t tgt h (j y)
  refine ⟨⟨F,fun y => fderiv ℝ (F y) 0,origin,smooth,
    fun y => ((smooth y).differentiableAt (by norm_num)).hasFDerivAt,?_⟩⟩
  intro y
  filter_upwards [push y] with z hz
  change j.symm (φ.symm (η.symm (T.cover (η (φ (j y))) (F y z)))) = _
  change η.symm _ = φ (j (B.cover (j.symm (j y)) z)) at hz
  rw [hz,φ.symm_apply_apply,j.symm_apply_apply,j.symm_apply_apply]

include tgt in
theorem regular (y : P.Curve) (h : y ≠ none) (n : P.f (P.xCoord y) ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ HasDerivAt (fun z => P.xCoord (η.symm (Tube.scaled T.cover (η y) z))) t 0 := by
  have d := transported_centered η T.cover T.centered
  obtain ⟨t,nt,ht⟩ := tgt.ordinary_derivative d y h n
  have half : HasDerivAt (fun z : ℂ => z/2) (1/2) 0 := (hasDerivAt_id' _).div_const _
  have a : HasDerivAt (fun z => P.xCoord (transported η T.cover y z)) t ((0:ℂ)/2) := by
    simpa only [zero_div] using ht
  have comp := a.comp 0 half
  exact ⟨t*(1/2),mul_ne_zero nt (by norm_num),comp⟩

#print axioms forward
#print axioms regular
end
end Bolza.Geo.MarkedDisk
