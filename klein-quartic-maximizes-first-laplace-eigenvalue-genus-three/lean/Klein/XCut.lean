import NCSurface
/-! # From the measured cut to a calibrated reference
Only the two stress products on general fields enter the comparison.
Classical derivatives are required for the trial field and eigenmodes. -/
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

open Gallery
variable {c : Calculus H}

structure Readings (model : Model μ ν c g) where
  traces : TraceBanks c
  bankMeasure : Measure B
  finite : IsFiniteMeasure bankMeasure
  lengths : Fin 36 → ℝ
  arclength : bankMeasure.real Set.univ = ∑ k, lengths k
  edge : ∀ k, lengths k ≤ 1
  coord : B → ℂ
  radius : ∀ᵐ y ∂bankMeasure, ‖coord y‖ ≤ 0.301
  integrable : Integrable (fun y => Tiles.gradient (coord y)) bankMeasure
  norm : ‖traces.restriction model.f‖^2 = ∫ y, Tiles.gradient (coord y) ∂bankMeasure
  read : H → Readout
  integrate : ∀ w, ∀ i < 8, ∀ j < 8, traces.mirror.matrix w i j =
    ∑ b ∈ range 36, contribution (read w) i j b
  finiteColumn : Transport (read model.f)
  common : ∀ w, c.global w → c.lap w = g • c.u w →
    ∀ b ∈ range 36, ∀ d ∈ range 36, opposite b d →
    ∀ n, ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1, read w b n i y = read w d n i y
namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open ComplexColumn Gallery
variable [CompactSpace S] [BorelSpace S]

structure CutData (d : Seed a) (l : Readings a.sectionData.data.model) where
  mirrors : Glass.Mirrors g (l.read a.projected)
  shear : Shear a mirrors
  periods : HolomorphicPeriods mirrors.count
  restriction : Restriction d shear periods
  gauge : d.GaugeData shear.m
  tensor : TensorLaw d.disks gauge.W

namespace CutData
variable {a} {d : Seed a} {l : Readings a.sectionData.data.model} (m : CutData a d l)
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


def marked : Marked a.sectionData.data.model where
  traces := l.traces
  calibration := m.calib
  bankMeasure := l.bankMeasure
  finite := l.finite
  lengths := l.lengths
  arclength := l.arclength
  edge := l.edge
  coord := l.coord
  radius := l.radius
  integrable := l.integrable
  norm := l.norm
  read := l.read
  integrate := l.integrate
  finiteColumn := l.finiteColumn
  common := l.common
  components := m.mirrors.count
  pieces := m.mirrors.pieces
  split := m.mirrors.split
  collar := m.mirrors.collar
  restriction := m.mirrors.sectionAt
  period := m.mirrors.period
  variation i hi j hj := (m.derivative ⟨i,hi⟩ ⟨j,hj⟩).unique (m.mirrors.variation i j)

def base : Klein.SpectralSurface.Base μ ν g := ⟨H,a,m.marked⟩
#print axioms base
end CutData
end Tiles.Triangulation
end
end Klein.Stability
