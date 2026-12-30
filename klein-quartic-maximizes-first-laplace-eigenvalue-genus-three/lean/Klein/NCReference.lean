import NCGauge
import NXPairing
import NVPairing
import NYOrthogonal
import MReference

/-! # Calibration from one reference geometry

The local shear, the periods, and the first variation use the same strips.
The coordinates of the harmonic summand are recovered from tensor
integration by parts and the periods. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open ComplexColumn Gallery
variable [CompactSpace S] [BorelSpace S]

structure MirrorData (d : Seed a) where
  traces : TraceBanks a.domain.calculus
  atlas : Glass.Charts a.sectionData.data.model
  measure : Glass.MeasureData atlas traces
  products : Glass.Isometry atlas traces
  mirrors : Glass.Mirrors g (atlas.read a.projected)
  shear : Shear a mirrors
  periods : HolomorphicPeriods mirrors.count
  restriction : Restriction d shear periods
  gauge : d.GaugeData shear.m
  tensor : TensorLaw d.disks gauge.W

namespace MirrorData
variable {a} {d : Seed a} (m : MirrorData a d)
abbrev calib := m.periods.periods.calibration a.spectrum d.matrix

theorem coordinates : m.gauge.y = m.periods.periods.tangent := by
  apply d.identify m.periods
  intro z
  rw [← d.cancel m.gauge.integrable m.gauge.split
    (m.tensor.zero (d := d)) z]
  exact m.restriction.pairing z

theorem derivative (i j : ComplexTest.I) :
    HasDerivAt (m.mirrors.deformation i.val j.val)
      (m.calib.symmetry.L m.calib.symmetry.twist.vector i.val j.val) 0 := by
  have e := m.shear.variation i j
  rw [m.gauge.matrix i j,m.coordinates,← m.periods.periods.matrix a.spectrum d.matrix] at e
  exact e

def geometry : MirrorGeometry a.sectionData.data.model m.calib where
  traces := m.traces
  atlas := m.atlas
  measure := m.measure
  products := m.products
  mirrors := m.mirrors
  twist i hi j hj := m.derivative ⟨i,hi⟩ ⟨j,hj⟩

def base : Klein.SpectralSurface.Base μ ν g :=
  ⟨H, a, m.geometry.marked⟩

#print axioms coordinates
#print axioms derivative
#print axioms base
end MirrorData
end Tiles.Triangulation
end
end Klein.Stability
