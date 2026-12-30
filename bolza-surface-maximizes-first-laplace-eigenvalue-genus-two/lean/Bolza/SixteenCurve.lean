import SixteenAtlas
import FifteenLocalization
import RealCurveSeparation

/-! # Localization on a compactified quintic using its own covering maps

The integrals and spectral expansion use the very same jets and
probability area as the cylinder and the family of disk charts.
The radial test data are constructed only after the gap estimate. -/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

scoped instance curveBorelSpace (Y : Geo.Quintic) : BorelSpace Y.Curve := ⟨rfl⟩

structure TubeData (X : Geo.Moduli) (d : ℝ) extends Surface X d where
  atlas : Disk.Atlas P d

namespace TubeData
variable {X : Geo.Moduli} {d : ℝ} (a : TubeData X d)

theorem systole (high : 3.838878 ≤ d) : 2.745426 < a.atlas.ℓ :=
  a.atlas.systole high

def localData (high : 3.838878 ≤ d) : LocalData X d :=
  ⟨a.toSurface, a.atlas.radial high⟩

theorem threshold (high : 3.838886 ≤ d) : 3.838878 ≤ d :=
  le_trans (by norm_num) high

theorem sharp (high : 3.838886 ≤ d) :
    2.745426 < a.atlas.ℓ ∧
    (∫ x, (a.P.U x-2)^2 ∂a.ν) < 0.005526739 ∧
    (a.P.third/0.102803)^2 + (a.P.fifth/7.809937)^2 < 1 ∧
    ∀ x, 1.60746 < a.P.U x ∧
      ((a.localData (threshold high)).radial x).b < 8.71455 ∧ a.P.rho x < 2.71066 :=
  ⟨a.systole (threshold high), (a.localData (threshold high)).sharp high⟩

#print axioms systole
#print axioms localData
#print axioms sharp

end TubeData
end
end Bolza.Crossing
