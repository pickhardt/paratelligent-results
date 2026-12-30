import SixteenFrame
import SixteenRadius
import SixteenSystole

/-! # From the shortest core to radial data at every center

The shortest length is specified by the infimum of nontrivial
displacements of lifts, expressed using cosh of the distance.
No value for the infimum and no radius of injectivity is supplied. -/
namespace Bolza.Disk
open Set MeasureTheory Crossing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {ν : Measure X}

structure Atlas (P : JetPair ν) (d : ℝ) where
  ℓ : ℝ
  cylinder : Tube.Cylinder ν d ℓ
  cover : X → ℂ → X
  sys : sInf (PeriodDisk.displacements cover) = Real.cosh ℓ
  frames : Frames P cover

namespace Atlas
variable {P : JetPair ν} {d : ℝ} (a : Atlas P d)

omit [T2Space X] [BorelSpace X] in
theorem systole (high : 3.838878 ≤ d) : 2.745426 < a.ℓ :=
  a.cylinder.systole high

omit [T2Space X] [BorelSpace X] in
theorem radius (high : 3.838878 ≤ d) :
    0.3547 < (Real.tanh (a.ℓ / 4))^2 :=
  tanh_bound (a.systole high)

omit [T2Space X] [BorelSpace X] in
theorem injective (high : 3.838878 ≤ d) (x : X) :
    Set.InjOn (a.cover x) (patch 0.3547) :=
  embedded a.sys (a.systole high) x

def radial (high : 3.838878 ≤ d) (x : X) : RadialData P x :=
  a.frames.radial x (a.injective high x)

#print axioms systole
#print axioms injective
#print axioms radial
end Atlas
end
end Bolza.Disk
