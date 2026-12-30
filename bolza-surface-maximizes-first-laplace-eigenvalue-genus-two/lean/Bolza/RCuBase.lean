import PContour
import PFiLinear

/-! # The antiholomorphic coefficient in the ordinary affine coordinate -/
namespace Bolza.Geo.Pole
open PeriodSym.Curve
noncomputable section

def anti (α : TangentForm) (r : Point) : ℂ := (α r 1 + Complex.I * α r Complex.I) / 2

end
end Bolza.Geo.Pole
