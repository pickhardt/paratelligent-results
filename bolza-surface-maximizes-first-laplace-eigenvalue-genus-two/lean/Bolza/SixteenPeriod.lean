import SixteenCurve
import FifteenPeriod

/-! # The spectral-to-period comparison starting from cylinder and frame data -/
namespace Bolza.Geo.UniformContours
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

theorem from_tube {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density) (H : SurfaceLaw)
    (eh : ClassicalEhresmann) (W : TransportedPeriods s.hom)
    {x : Moduli} {d : ℝ} (a : Crossing.TubeData x d) (high : 3.838886 ≤ d) :
    ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
      ∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x := by
  exact from_crossing s m k t ex u H eh W
    (a.localData (Crossing.TubeData.threshold high)) high

#print axioms from_tube
end
end Bolza.Geo.UniformContours
