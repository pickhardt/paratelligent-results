import RealDerivativePair
import RealModes

/-! A differential is evaluated on a tangent vector given by its
component in the unit frame. Its exact part has a global primitive,
and its harmonic part uses the monic pair and their conjugates. -/
namespace Bolza.Geo
open PeriodSym.Curve
open scoped ComplexConjugate
noncomputable section

abbrev TangentForm := Point → ℂ → ℂ

def expandForm (ρ : Point → ℝ) (w : functions) (x y : Weights) : TangentForm :=
  fun p v => dw ρ w p v + oneForm ρ x p * v + conj (oneForm ρ y p) * conj v

end
end Bolza.Geo
