import KMatch
import KCoordinates
import KRepresent

/-! # Matching a marking to the chosen target surface

The differential equation, regularity of the inverse and the
compatibility of the two curvature formulas are conclusions here.
The moduli representative used by the marking can be arbitrary.
-/
namespace Bolza.Geo.MarkedDisk
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Filter Topology Crossing
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 30000

theorem identify {B : Uniformized Quintic.base.moduli} {x : Moduli} {T : Uniformized x}
    (j : B.Y.Curve ≃ₜ Quintic.base.Curve)
    (src : Forward Quintic.base (transported j.symm B.cover))
    {P : Quintic} (φ : Quintic.base.Curve ≃ₜ P.Curve)
    (tgt : Forward T.Y T.cover) (same : P.moduli = x)
    {ρ : Point → ℝ} (m : HyperbolicData ρ)
    (k : MonicFrames B.centered (area B.ν) m.disks)
    (points : ∀ y, k.point y = Quintic.basePoint (j y))
    (v : m.density.product.Q)
    (small : ∀ z, ‖m.density.product.quadratic.bel v z‖ < 1)
    (real : Realizes ρ (m.density.product.quadratic.bel v) P φ) :
    Nonempty (Matched k T φ) := by
  obtain ⟨η,forward⟩ := lift_model T.centered tgt (T.surface.trans same.symm)
  exact matched j src φ η forward m k points Curv.coordinates v small real

#print axioms identify
end
end Bolza.Geo.MarkedDisk
