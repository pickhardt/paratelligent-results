import FrameFields

/-! Smooth integrability stated for fields in the usual holomorphic
coframes on the two charts. The orientation convention is fixed by
the action on the chosen integral bases. -/
namespace Bolza.Geo
open PeriodSym.Curve
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

def FrameUniformization (ρ : Point → ℝ) (h : IntegralHomology) : Prop :=
  ∀ a ∈ functions, ∀ c, ChartTensor ρ c →
    (∀ x v, endomorphism a c x (endomorphism a c x v) = -v) →
    (∀ x v, v ≠ 0 → 0 < (conj v * endomorphism a c x v).im) →
    ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
      Positive h q f ∧ SmoothMap q f ∧ Conformal ρ a c q f

theorem FrameUniformization.toUniformization {ρ : Point → ℝ} {h : IntegralHomology}
    (unif : FrameUniformization ρ h) (m : FrameMetric ρ) (d : Density ρ) :
    Uniformization ρ h := by
  intro a ha c hc
  exact unif a (ChartFrame.scalar m ha) c (ChartFrame.tensor m d hc)

#print axioms FrameUniformization.toUniformization
end
end Bolza.Geo
