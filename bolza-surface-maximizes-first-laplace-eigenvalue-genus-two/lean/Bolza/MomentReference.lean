import MomentBase
import NineteenMoments

/-! # The polynomial data in the orthonormal frame of the base sector -/
namespace Bolza.Moment
open Cub.Trace
noncomputable section
def defect (x y : ℝ) := 1 - Triangle.radiusSq (Triangle.chart Triangle.P Triangle.Q (x,y))
def reference (r : TrialIntegrals) (x y : ℝ) : State where
  u i := T x y i / r.f
  g i := (defect x y : ℂ) * grad x y i / (r.f : ℂ)
  h i := (defect x y : ℂ) * corr x y i / (r.h : ℂ)
  plus i := -Complex.I * mu x y i / (r.q : ℂ)
  minus i := mu x y i / (r.q : ℂ)
  density := meanMu x y / r.q^2
end
end Bolza.Moment
