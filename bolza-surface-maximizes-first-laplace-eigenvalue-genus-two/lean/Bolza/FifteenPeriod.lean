import FifteenLocalization
import FourteenBridge

/-! # The crossing-to-period implication

This result is independent of every trial function and of the heat
comparison on Bolza. The representative produced at the end carries
the same moduli class as the surface supplying the spectral sums.
-/
namespace Bolza.Crossing.LocalData
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000

theorem joint_tensor {x : Geo.Moduli} {d : ℝ} (a : LocalData x d) (high : 3.838886 ≤ d) :
    ((a.chart high).m.R3 / (0.714*0.102803))^2 +
    ((a.chart high).m.R5 / (0.535*7.809937))^2 < 1 := by
  have e := a.factors high
  refine lt_of_le_of_lt (add_le_add ?_ ?_) (a.sharp high).2.1
  · apply pow_le_pow_left₀ (div_nonneg (a.chart high).rpos (by norm_num))
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [e.1]
  · apply pow_le_pow_left₀ (div_nonneg (a.chart high).vpos (by norm_num))
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [e.2]

end
end Bolza.Crossing.LocalData

namespace Bolza.Geo.UniformContours
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

theorem from_crossing {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density) (H : SurfaceLaw)
    (eh : ClassicalEhresmann) (W : TransportedPeriods s.hom)
    {x : Moduli} {d : ℝ} (a : Crossing.LocalData x d) (high : 3.838886 ≤ d) :
    ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
      ∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x := by
  obtain ⟨hv,hg,hf⟩ := a.expansion.ordered.bounds high a.P.H_three a.P.H_five
  exact projective s m k t ex u H eh W (a.chart high) hg hf hv

#print axioms Bolza.Crossing.LocalData.joint_tensor
#print axioms from_crossing
end
end Bolza.Geo.UniformContours
