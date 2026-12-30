import RealMonic
import RealRiemann

/-! Pointwise coefficients and periods of the harmonic part. Everything
uses the two actual monic differentials on the reference curve. -/
namespace Bolza.Geo
open PeriodHodge MeasureTheory PeriodSym.Curve
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

abbrev Weights := Fin 2 → ℂ

def oneForm (ρ : Point → ℝ) (x : Weights) (p : Point) :=
  x 0 * rawOmega ρ 0 p + x 1 * rawOmega ρ 1 p

def vector (r : Reference) (x : Weights) : Ambient := x 0 • r.raw 0 + x 1 • r.raw 1

namespace Density
variable {ρ : Point → ℝ} (d : Density ρ)

def combine (x : Weights) : d.space := x 0 • d.basis 0 + x 1 • d.basis 1

theorem combine_period (r : Reference) (x : Weights) :
    d.period r (d.combine x) = vector r x := by
  rw [combine,map_add,map_smul,map_smul,d.period_basis,d.period_basis]; rfl

theorem combine_ae (x : Weights) :
    ∀ᵐ p ∂SheetArea.measure ρ, (d.combine x).val p = oneForm ρ x p := by
  change ∀ᵐ p ∂SheetArea.measure ρ,
    (x 0 • (d.basis 0).val + x 1 • (d.basis 1).val) p = _
  rw [d.basis_eq,d.basis_eq]
  filter_upwards [Lp.coeFn_add (x 0 • d.mode 0) (x 1 • d.mode 1),
    Lp.coeFn_smul (x 0) (d.mode 0), Lp.coeFn_smul (x 1) (d.mode 1),
    d.mode_ae 0, d.mode_ae 1] with p ha h0 h1 e0 e1
  simp only [ha,Pi.add_apply,h0,h1,Pi.smul_apply,e0,e1,smul_eq_mul,oneForm]

#print axioms combine_period
#print axioms combine_ae
end Density
end
end Bolza.Geo
