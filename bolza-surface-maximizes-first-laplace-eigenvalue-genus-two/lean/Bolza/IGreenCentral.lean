import HCentral
import MSpectral

/-! # Central spectral inputs for the comparison

The two records are defined in MInputs and MSpectral. This import
combines the resolution constructed from the scalar basis with the
central comparison in HCentral.
-/
namespace Bolza.Geo.CentralSpectral
open Quasi Quasi.Surface Poincare.Center PeriodSym.Curve PC MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 30000

/-- The monic products exhaust the real weak kernel. The upper bound comes
from the marked presentation on this same centered cover. -/
theorem exact_rank {B : Crossing.Uniformized Quintic.base.moduli} (s : CentralSpectral B)
    {ρ : Point → ℝ} {d : MonicDisks ρ} (k : MonicFrames B.centered (area B.ν) d)
    (w : ProductMetric ρ) :
    Module.finrank ℝ ((canonical B.centered (area B.ν)).core
      s.inputs.stokes).diskTests.toLowering.harmonic = 6 :=
  k.weak_rank w s.meas s.inputs.stokes s.upper

#print axioms inputs
#print axioms upper
#print axioms exact_rank
end
end Bolza.Geo.CentralSpectral
