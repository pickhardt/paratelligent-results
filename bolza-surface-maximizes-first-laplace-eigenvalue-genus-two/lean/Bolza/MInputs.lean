import LFinal
import NextMatrix
import NextSystole
import NineteenMeasure
import NineteenSurface
import EighteenHeat
import SeventeenCurve

/-! # From the marked octagon to the weak dimension bound

The mark determines one orbit presentation. The displacement estimate
propagates it to disks about every point. The area law on those same
disks gives the Stokes witness and the evaluation inequality.
-/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 26000

theorem central_stokes (B : Crossing.Uniformized Quintic.base.moduli) :
    Stokes B.centered (area B.ν) :=
  stokes_scaled_of_charts B.centered B.charts _ ENNReal.ofReal_ne_top

/-- Only the geometry of the marked surface is used in this estimate. -/
theorem marked_upper {B : Crossing.Uniformized Quintic.base.moduli}
    (mark : B.Y.Curve) (sides : Mirrors.Oct.Presentation (B.cover mark))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => B.cover x z) :
    Module.rank ℝ ((canonical B.centered (area B.ν)).core
      (central_stokes B)).diskTests.toLowering.harmonic ≤ 6 :=
  WeakRank.bolza_upper B.centered meas B.charts
    ((Mirrors.Oct.presentation_iff.mp sides).lengths B.centered)

structure CenterInputs (B : Crossing.Uniformized Quintic.base.moduli) where
  mark : B.Y.Curve
  sides : Mirrors.Oct.Presentation (B.cover mark)
  res : Resolution (area B.ν) B.cover
  trace : Thermal.DiskTrace B.ν B.cover res.lam
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => B.cover x z)

namespace CenterInputs
variable {B : Crossing.Uniformized Quintic.base.moduli}

/-- Retain the original projection syntax for consumers of the resolution. -/
theorem stokes (_s : CenterInputs B) : Stokes B.centered (area B.ν) :=
  central_stokes B

theorem upper (s : CenterInputs B) :
    Module.rank ℝ ((canonical B.centered (area B.ν)).core
      s.stokes).diskTests.toLowering.harmonic ≤ 6 :=
  marked_upper (B:=B) s.mark s.sides s.meas

#print axioms central_stokes
#print axioms marked_upper
#print axioms stokes
#print axioms upper
end CenterInputs
end
end Bolza.Geo
