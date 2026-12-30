import FourteenUniform

/-! State the first-kind relation before any choice of Hodge coordinates.
A transported symplectic basis reads a first-kind differential on each
moving circle using the integral class of the original circle. Its wedge
with the conjugate is the sum over the two sheets. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PC PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def TransportedPeriods (c : IntegralHomology) : Prop :=
  ∀ (a : Wide.Parameters) (Y : Wide.Lifts), Wide.Motion a Y → ∀ u v : ℂ,
    ∃ w : Ambient,
      (∀ i, (∑ j, (c.read Quintic.base
        (Quintic.base.loop (circles i).x (circles i).y) j : ℂ) * w j) =
          Wide.periods Y u v i) ∧
      cross w (bar w) = -4 * Complex.I *
        ((∫ z : ℂ, ‖u+v*z‖^2 / ‖a.poly 1 z‖ : ℝ) : ℂ)

private theorem normalize_wedge (J : ℝ) :
    factor * (-4 * Complex.I * (J : ℂ)) = ((J/(2*Real.pi) : ℝ) : ℂ) := by
  unfold factor
  push_cast
  have nn : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  linear_combination (-8 * (Real.pi : ℂ) * (J : ℂ)) * Complex.I_sq

theorem TransportedPeriods.comparison {c : IntegralHomology} (W : TransportedPeriods c)
    (R : Reference) (hR : ∀ i, R.γ i = c.read Quintic.base
      (Quintic.base.loop (circles i).x (circles i).y))
    (k : R.Canonical) : Wide.Polarization := by
  intro a Y h u v
  obtain ⟨w,e,p⟩ := W a Y h u v
  have eq : Fixed.readout.symm (Wide.periods Y u v) = R.marking w := by
    apply Fixed.readout.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = Fixed.periods (R.marking w)
    rw [R.compare]
    funext i
    simp only [evaluate,LinearMap.coe_mk, AddHom.coe_mk,hR,e]
  rw [eq,hodgeMass,← Reference.Canonical.conjugate,k.pairing,p,normalize_wedge,Complex.ofReal_re]

namespace UniformContours
variable {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density)
    (H : SurfaceLaw) (eh : ClassicalEhresmann) (W : TransportedPeriods s.hom)

include s m k t W in
theorem polarization : Wide.Polarization := by
  apply W.comparison _ _ ((s.first m.density k t).canonical m.density)
  intro i
  exact (s.withPeriods t).central_read _

include s m k t ex u H eh W in
theorem centered {x : Moduli} {g f V : ℝ} (A : ChartTensor.Centered x g f V)
    (hg : g < 0.104) (hf : f < 7.82) (hv : V < 0.00554) :
    ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
      ∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x :=
  locate s m k t ex u H eh (polarization s m k t W) A hg hf hv

#print axioms polarization
#print axioms centered
end UniformContours
end
end Bolza.Geo
