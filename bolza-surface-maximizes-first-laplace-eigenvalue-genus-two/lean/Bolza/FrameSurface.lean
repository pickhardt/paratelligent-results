import FrameScale
import NaturalRegular

/-! Smooth surface integrability and the genus-two classification.
The matrix of J is tested directly in each holomorphic coframe. The
conclusion is a smooth homeomorphism satisfying the Cauchy–Riemann
equation at each pair of regular affine points. The statement uses
neither metric data nor homology coordinates. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts ChartFrame MeasureTheory Quintic
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def SurfaceLaw : Prop :=
  ∀ a c : Point → ℂ,
    (∀ g : CurveGerm, ∀ v : ℂ, ContDiffAt ℝ ∞
      (fun z => value (fun _ => 1) g z *
        endomorphism a c (g.point z) (v / value (fun _ => 1) g z)) g.t) →
    (∀ x v, endomorphism a c x (endomorphism a c x v) = -v) →
    (∀ x v, v ≠ 0 → 0 < (conj v * endomorphism a c x v).im) →
    ∃ q : Quintic, ∃ f : base.Curve ≃ₜ q.Curve, SmoothMap q f ∧
      ∀ p, P (abscissa p) ≠ 0 →
        (∃ z : {r : ℂ × ℂ // r.2^2 = q.f r.1}, z.val.2 ≠ 0 ∧ f (basePoint.symm p) = some z) →
        ∀ v, push (fun _ => 1) q f p (endomorphism a c p v) =
          Complex.I * push (fun _ => 1) q f p v

theorem SurfaceLaw.realize (H : SurfaceLaw) {ρ : Point → ℝ} (d : Density ρ) :
    ∀ a ∈ functions, ∀ c, ChartTensor ρ c →
      (∀ x v, endomorphism a c x (endomorphism a c x v) = -v) →
      (∀ x v, v ≠ 0 → 0 < (conj v * endomorphism a c x v).im) →
      ∃ q : Quintic, ∃ f : base.Curve ≃ₜ q.Curve,
        SmoothMap q f ∧ Conformal ρ a c q f := by
  intro a ha c hc sq pos
  obtain ⟨q,f,sm,e⟩ := H a c (hc.coordinate d ha) sq pos
  refine ⟨q,f,sm,?_⟩
  letI := SheetArea.nonatomic ρ
  filter_upwards [regular_full (SheetArea.measure ρ) (Equiv.refl Point),
    Natural.regular_image ρ f] with p hp hf
  intro v
  have m := e p hp hf (v / (Real.sqrt (ρ p) : ℂ))
  simpa only [push,Real.sqrt_one,Complex.ofReal_one,div_one,endomorphism_div] using m

#print axioms SurfaceLaw.realize
end
end Bolza.Geo
