import NMark
import PVSharper
import MComparison

/-! # The maximum with the marking proved
The charts, single arcs and reflection of a competitor are derived from the four
textbook facts of `marking`.
The other data of the competitor stay explicit. -/
namespace Klein.CellComparison
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

/-- The four textbook facts for one competitor. -/
structure Textbook {lam : ℝ} {l : ℕ → ℝ} (atlas : Pants.Atlas M K model) (x : X)
    (C : CurveComparison.Curves lam l) : Prop where
  relations : CurveComparison.PantsRelations C
  determined : CurveComparison.LengthsAndTwists atlas x C
  glued : CurveComparison.GluedGroup C
  intersections : Pants.Weave.Paving.Joint.FormUpToSign C.deck

/-- The data of a competitor. Only the last field concerns the marking. -/
structure CompetitorData (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  plane : Plane (eig x) l
  regions : Regions plane
  area : letI := plane.area.measurable; plane.anchor.AreaLaw plane.area.μ
  pair : Pairing (C:=plane.cycles.toFamily) plane.area
  limits : letI := plane.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=plane.cycles.toFamily) ⟨sys,sorted,plane.frames.volume area,plane.frames.recenter⟩
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusData regions.curves.domains U)
  textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Free regions.curves.domains.supports →
    Textbook atlas x regions.curves

def CompetitorData.normal (a : CompetitorData atlas eig x) (sys : 3.92932 < a.l 0) :
    NormalData atlas eig x := by
  have lower : ∀ i, 3.92932 < a.l i := fun i => sys.trans_le (a.sorted (Nat.zero_le i))
  refine ⟨a.lam, a.first, a.l, a.ordered, a.sorted, a.crossing, a.selberg,
    a.plane, a.regions, a.area, a.pair, a.limits, a.torus, fun h f => ?_⟩
  have t := a.textbook lower h f
  exact CurveComparison.marking t.relations t.determined t.glued t.intersections lower
    (fun i hi => (a.sorted (show i ≤ 18 by omega)).trans_lt h)

#print axioms CompetitorData.normal
end
end Klein.CellComparison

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

def CompetitorAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p)
    (m : CellComparison.CompetitorData P.atlas objective (forget p)),
    Nonempty (Tubes.Sakurai Y (m.l 0))

theorem CompetitorAt.words {P : Chart Parameter} (w : CompetitorAt P Y) (d : Surface Y)
    (high : 2.6779329066 ≤ d.eigenvalue) : WordsAt P Y := by
  obtain ⟨p,e,m,⟨b⟩⟩ := w
  have hi : 2.677930 ≤ first Y :=
    (show (2.677930:ℝ) ≤ 2.6779329066 by norm_num).trans (high.trans_eq d.equality)
  exact ⟨p,e,m.normal (Tubes.metric_systole b.bounds hi),⟨b⟩⟩

namespace Quartic
variable (q : Quartic a)

/-- The Klein quartic is the unique maximum, given its reference data and
deformations and, for each competitor, its data and the four textbook facts. -/
theorem maximum_of_textbook (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → CompetitorAt q.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧ (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ K)) :=
  q.maximum localLaw d (fun h => (w h).words d h)

theorem alternative_of_textbook (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → ¬ Nonempty (Y ≃ᵢ K) → CompetitorAt q.chart Y) :
    Nonempty (Y ≃ᵢ K) ∨
    0.00000000004786302281385007934 < a.eigenvalue - d.eigenvalue ∨
    ∃ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) ∧ 0 < ‖h‖ ∧
      ‖h‖ < 0.00000000182 ∧ 0.02633 * ‖h‖ ≤ a.eigenvalue - d.eigenvalue :=
  q.alternative localLaw d (fun h i => (w h i).words d h)

#print axioms maximum_of_textbook
#print axioms alternative_of_textbook
end Quartic
end
end Klein.Hexagonal.Poisson
