import IGreenSpectral
import MInputs

/-! # Central data after discharging Stokes and Green

The heat trace and classical eigenfunctions refer to the same ordered
spectrum. Their resolution uses the disk area formula, which also supplies
Stokes for the weak kernel. The octagon presentation and disk charts
give the dimension bound.
-/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 28000

structure CentralSpectral (B : Crossing.Uniformized Quintic.base.moduli) where
  mark : B.Y.Curve
  sides : Mirrors.Oct.Presentation (B.cover mark)
  res : SpectralData (area B.ν) B.cover
  trace : Thermal.DiskTrace B.ν B.cover res.lam
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => B.cover x z)

def CentralSpectral.inputs {B : Crossing.Uniformized Quintic.base.moduli}
    (s : CentralSpectral B) : CenterInputs B where
  mark := s.mark
  sides := s.sides
  res := s.res.resolution B.centered (central_stokes B)
  trace := s.trace
  meas := s.meas

theorem CentralSpectral.upper {B : Crossing.Uniformized Quintic.base.moduli}
    (s : CentralSpectral B) :
    Module.rank ℝ ((canonical B.centered (area B.ν)).core
      (central_stokes B)).diskTests.toLowering.harmonic ≤ 6 :=
  s.inputs.upper

#print axioms CentralSpectral.upper

#print axioms central_stokes
#print axioms CentralSpectral.inputs
end
end Bolza.Geo
