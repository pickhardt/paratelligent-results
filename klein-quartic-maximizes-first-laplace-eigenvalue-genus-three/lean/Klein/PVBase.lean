import PVFrame
import PVSurface
import PVRigid
import PVNormal
import HWordEquiv
import AChart
import CInputs

/-! # The reference and competitor supplied separately
The reference uses the fixed l² norm on twelve coordinates.
The trace branch of the competitor uses free homotopy words. -/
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

structure Quartic (a : Surface K) where
  presentation : KleinPresentation K
  scalar : Reference a.calculus
  vectors : WeakJet.Foundation scalar.scalar
  coordinates : LocalCoordinates Parameter
  annulus : ∀ h, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Cylinder.Deformation ‖h‖ (8 * scale) (coordinates.P h).val)

namespace Quartic
variable (q : Quartic a)

def chart : Chart Parameter := q.coordinates.chart q.annulus

def source : Data Parameter (objective basepoint) :=
  (a.calculus.equality.trans q.presentation.value) ▸ q.scalar.data q.vectors

include q in
theorem interval : 2.67793290664785 < a.eigenvalue ∧ a.eigenvalue < 2.67793290664788 := by
  rw [a.normalized]
  exact q.scalar.classical

end Quartic

def WordsAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p)
    (m : CellComparison.NormalData P.atlas objective (forget p)),
    Nonempty (Tubes.Sakurai Y (m.l 0))

theorem from_cut {p : Marking} {ℓ : ℝ}
    (s : Reference a.calculus) (k : KleinPresentation K)
    (d : Surface Y) (e : Y ≃ᵢ Glued p) (h : FootData p)
    (sys : SystolicBound Y ℓ) (b : Tubes.Sakurai Y ℓ) :
    d.eigenvalue ≤ a.eigenvalue ∧
      (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ K)) ∧
      (Nonempty (Y ≃ᵢ K) ∨ 0.00000290664785 < a.eigenvalue - d.eigenvalue) := by
  rw [d.normalized,a.normalized]
  exact rigid a.calculus s k d.calculus e h sys b

#print axioms from_cut
#print axioms Quartic.source
#print axioms Quartic.chart
end
end Klein.Hexagonal.Poisson
