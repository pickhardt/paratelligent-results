import PVSharper
import MLocalData

/-! The old WordsAt is obtained in the spectral window. In particular
the length floor in the synchronization theorem is not a new input. -/
namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison KleinMap
open Stability.Tiles.Triangulation.Standard.MirrorCut
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000
variable {K Y : Type} [MetricSpace K] [MetricSpace Y] [CompactSpace K] [CompactSpace Y]
variable {a : Surface K} {d : Surface Y}

def PlacedAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p)
    (m : CellComparison.PlacementData P.atlas objective (forget p)),
    Nonempty (Tubes.Sakurai Y (m.l 0))

theorem PlacedAt.words {P : Chart Parameter} (w : PlacedAt P Y) (d : Surface Y)
    (high : 2.6779329066 ≤ d.eigenvalue) : WordsAt P Y := by
  obtain ⟨p,e,m,⟨b⟩⟩ := w
  have hi : 2.677930 ≤ first Y :=
    (show (2.677930:ℝ) ≤ 2.6779329066 by norm_num).trans (high.trans_eq d.equality)
  exact ⟨p,e,m.normal (Tubes.metric_systole b.bounds hi),⟨b⟩⟩

namespace Quartic
variable (q : Quartic a)

theorem maximum_of_placement (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → PlacedAt q.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧ (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ K)) :=
  q.maximum localLaw d (fun h => (w h).words d h)

theorem alternative_of_placement (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → ¬ Nonempty (Y ≃ᵢ K) → PlacedAt q.chart Y) :
    Nonempty (Y ≃ᵢ K) ∨
    0.00000000004786302281385007934 < a.eigenvalue - d.eigenvalue ∨
    ∃ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) ∧ 0 < ‖h‖ ∧
      ‖h‖ < 0.00000000182 ∧ 0.02633 * ‖h‖ ≤ a.eigenvalue - d.eigenvalue :=
  q.alternative localLaw d (fun h i => (w h i).words d h)

#print axioms PlacedAt.words
#print axioms maximum_of_placement
#print axioms alternative_of_placement
end Quartic
end
end Klein.Hexagonal.Poisson
