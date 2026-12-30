import PeriodDisk

/-! The angular mean of a real-valued function on a circle of squared radius t. -/
namespace Bolza.Disk
open Real
noncomputable section

def average (f : ℂ → ℝ) (t : ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..2*π, f (circleMap 0 (Real.sqrt t) θ)) / (2*π)

end
end Bolza.Disk
