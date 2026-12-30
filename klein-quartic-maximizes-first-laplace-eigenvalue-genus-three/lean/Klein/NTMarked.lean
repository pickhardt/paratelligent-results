import NTShear
import NTProducts
/-! From local lifts and the variation of the Dirichlet form to
the finite column and its spectral calibration. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}

namespace Mirrors
variable {D : Readout} (m : Mirrors g D)

def deformation (i j : ℕ) (t : ℝ) := ∑ k, energyChange (m.sectionAt k i) (m.sectionAt k j).dual t

theorem variation (i j : ℕ) :
    HasDerivAt (m.deformation i j)
      (∑ k, ((m.sectionAt k i).flow (m.sectionAt k j).dual).shear) 0 :=
  HasDerivAt.sum fun _ _ => derivative _ _

end Mirrors
end Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}


structure MirrorGeometry (model : Model μ ν c g) (a : Calibration H) where
  traces : TraceBanks c
  atlas : Glass.Charts model
  measure : Glass.MeasureData atlas traces
  products : Glass.Isometry atlas traces
  mirrors : Glass.Mirrors g (atlas.read (model.s.Y model.f))
  twist : ∀ i < 8, ∀ j < 8, HasDerivAt (mirrors.deformation i j)
    (a.symmetry.L a.symmetry.twist.vector i j) 0

namespace MirrorGeometry
variable {a : Calibration H} (d : MirrorGeometry model a)

def marked : Marked model where
  traces := d.traces
  calibration := a
  bankMeasure := d.measure.measure
  finite := d.measure.finite
  lengths k := Tiles.Atlas.length (Glass.wallAt k)
  arclength := d.measure.total
  edge _ := Tiles.Atlas.short _
  coord := d.measure.coord
  radius := Filter.Eventually.of_forall d.measure.radius
  integrable := d.measure.norm.1
  norm := d.measure.norm.2
  read := d.atlas.read
  integrate := d.products.stress
  finiteColumn := d.atlas.finiteColumn
  common := d.atlas.common
  components := d.mirrors.count
  pieces := d.mirrors.pieces
  split := d.mirrors.split
  collar := d.mirrors.collar
  restriction := d.mirrors.sectionAt
  period := d.mirrors.period
  variation i hi j hj := (d.twist i hi j hj).unique (d.mirrors.variation i j)

#print axioms marked
end MirrorGeometry
end
end Klein.Stability
