import KMarked

/-! # Matching the two marked disks

The ordinary locus of the target has full area, so its abscissa
determines the Beltrami equation almost everywhere. Full support and
the analytic form of the source coefficient give a smooth inverse at
every point, including the Weierstrass points.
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
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    (k : MonicFrames B.centered (area B.ν) m.disks)
    (points : ∀ y, k.point y = Quintic.basePoint (j y))

include src tgt points in
theorem matched (coord : Curv.LocalCoordinates) (v : m.density.product.Q)
    (small : ∀ z, ‖m.density.product.quadratic.bel v z‖ < 1)
    (real : Realizes ρ (m.density.product.quadratic.bel v) P φ) :
    Nonempty (Matched k T φ) := by
  letI : NoAtoms B.ν := B.diffuse
  letI : NoAtoms (area B.ν) := by
    constructor
    intro z
    simp [area,Measure.smul_apply,measure_singleton]
  have target : ∀ᵐ y ∂area B.ν, ∃ t : ℂ, t ≠ 0 ∧
      HasDerivAt (fun z => P.xCoord (η.symm (Tube.scaled T.cover (η (φ (j y))) z))) t 0 := by
    filter_upwards [P.ordinary_ae (area B.ν) (j.trans φ) (j.trans φ).injective] with y hy
    exact regular η tgt _ hy.1 hy.2
  letI : B.ν.IsOpenPosMeasure := full_support B.centered B.charts
  letI : (area B.ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul B.ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  obtain ⟨a⟩ := forward j src φ η tgt real.1
  have rr := MonicFrames.reads_forward m k j points φ η a target
  have law := k.forward_jacobian m.density.product φ a rr v small real
    (b := k.rotated m.density.product v) Filter.EventuallyEq.rfl
  have lt (y) : ‖k.rotated m.density.product v y‖ < 1 := by
    rw [MonicFrames.rotated,norm_mul,norm_inv,norm_pow,k.unit,one_pow,inv_one,one_mul]
    exact small _
  have d := transported_centered ((j.trans φ).trans η) T.cover T.centered
  obtain ⟨A⟩ := Curv.regular_change B.centered d (area B.ν) coord a
    (k.analytic m.density.product v) lt law
  obtain ⟨K⟩ := Curv.laws A B.centered d
  exact ⟨_,A,MonicFrames.reads_push m k j points φ η A target,K⟩

#print axioms matched
end
end Bolza.Geo.MarkedDisk
