import WTransfer
import WReader
import WCovariance

/-! # Naturality of the scalar Laplacian

Translate a matching jet and read it back in the operator domain.
Continuous representatives give pointwise equality of values on each
closed chamber. The Laplacians agree almost everywhere. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local instance] faces_full

theorem bulkMove_move (k : Symmetry.G) (f : Bulk) :
    ∀ᵐ x ∂μ, bulkMove k f (moveFace k x) = f x := by
  filter_upwards [(move_preserving k).quasiMeasurePreserving.ae (bulkMove_ae k f)]
    with x hx
  exact hx.trans (congrArg (fun y => f y) (inv_move k x))

theorem continuousRep_move (k : Symmetry.G) (f : Bulk) :
    ∀ᵐ x ∂μ, continuousRep (bulkMove k f) (moveFace k x) = continuousRep f x := by
  filter_upwards [(move_preserving k).quasiMeasurePreserving.ae (continuousRep_ae (bulkMove k f)),
    bulkMove_move k f,continuousRep_ae f] with x hx h y
  exact hx.trans (h.trans y.symm)

theorem Coding.natural (c : Coding) (a : Laws) (s : ContinuousValues) :
    (c.reader a).Natural := by
  intro k z hz
  let w : D := ⟨transfer k (c.graph.jet z),transfer_mem k (c.graph.index z)⟩
  refine ⟨c.graph.index.symm w,(c.global_iff_matches a _).mpr ?_,?_,?_⟩
  · rw [Graph.index_eq]
    exact transfer_matches k _ ((c.global_iff_matches a _).mp hz)
  · change ∀ x, continuousRep (valL (c.graph.jet (c.graph.index.symm w))) (moveFace k x) =
      continuousRep (valL (c.graph.jet z)) x
    rw [Graph.index_eq]
    exact move_value s w (c.graph.index z) k (bulkMove_move k (valL (c.graph.jet z)))
  · change ∀ᵐ x ∂μ, continuousRep (delta (c.graph.jet (c.graph.index.symm w))) (moveFace k x) =
      continuousRep (delta (c.graph.jet z)) x
    rw [Graph.index_eq]
    simp only [w,delta_transfer]
    exact continuousRep_move k _

#print axioms bulkMove_move
#print axioms continuousRep_move
#print axioms Coding.natural
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
