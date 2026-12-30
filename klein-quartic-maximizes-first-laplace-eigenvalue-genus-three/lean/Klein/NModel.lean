import NFinal
import DTiling
import DGeometry
import NDevelop

/-! # The model of the Klein quartic
The reference surface is taken to be the surface glued from the marking
`reference`. Its segments, tiling and feet are proved, so its presentation
needs only one number: the length of the shortest essential loop. -/
namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison KleinMap
open Stability.Tiles.Triangulation.Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- Textbook fact 5. The systole of the Klein quartic: every essential loop
has length at least 8 arcosh(1/2 + cos(2π/7)). -/
def KleinSystole : Prop :=
  SystolicBound (Glued reference) (8*invCosh (1/2 + Real.cos (2*Real.pi/7)))

theorem model_presentation (s : KleinSystole) : KleinPresentation (Glued reference) where
  segments := glued_segments reference
  cut := ⟨reference,reference_foot,⟨actualTiling reference⟩⟩
  systole := s

/-- The reference data still assumed for the model. -/
structure Model (a : Surface (Glued reference)) where
  systole : KleinSystole
  scalar : Reference a.calculus
  vectors : WeakJet.Foundation scalar.scalar
  coordinates : LocalCoordinates Parameter
  annulus : ∀ h, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Cylinder.DevelopedDeformation ‖h‖ (8 * scale) (coordinates.P h))

def Model.quartic {a : Surface (Glued reference)} (k : Model a) : Quartic a :=
  ⟨model_presentation k.systole,k.scalar,k.vectors,k.coordinates,
    fun h lo hi => (k.annulus h lo hi).map Core.Cylinder.DevelopedDeformation.toDeformation⟩

/-- The model is the unique maximum among the competitors that have data. -/
theorem Model.maximum {a : Surface (Glued reference)} (k : Model a)
    (localLaw : k.quartic.Realized) {Y : Type} [MetricSpace Y] [CompactSpace Y] (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → CompetitorAt k.quartic.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧
      (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ Glued reference)) :=
  k.quartic.maximum_of_textbook localLaw d w

#print axioms model_presentation
#print axioms Model.maximum
end
end Klein.Hexagonal.Poisson
