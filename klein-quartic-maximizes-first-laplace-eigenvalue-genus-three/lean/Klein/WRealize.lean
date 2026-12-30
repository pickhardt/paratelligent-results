import WReader
import WCoreSmooth

/-! Every smooth field has the prescribed jet in the concrete domain.
The linear representatives agree pointwise with continuous values and
first derivatives and almost everywhere with the remaining data. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

attribute [local instance] faces_full
namespace Coding
variable (c : Coding) (a : Laws)

theorem choose_view (p : Raw →L[ℝ] Bulk) (w : D) {f : Faces → ℝ} (v : Continuous f)
    (e : ∀ᵐ x ∂μ, p w.val x = f x) :
    c.view p (c.graph.index.symm w) = f := by
  change continuousRep (p (c.graph.jet _)) = f
  rw [Graph.index_eq]
  exact continuousRep_eq _ v e

theorem edge_eq (p : Raw →L[ℝ] EdgeL) (w : D) :
    ∀ᵐ x ∂ν, c.edgeV (c.side p (c.graph.index.symm w)) x = p w.val x := by
  have e := c.edge_ae p (c.graph.index.symm w)
  rw [Graph.index_eq] at e
  exact e

theorem data (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (w : D) (e : HasJet P w.val) :
    (c.reader a).Realizes P (c.graph.index.symm w) where
  value := congrFun (c.choose_view valL w (field_cont P h) e.value)
  first x b := by
    have k := congrFun (c.choose_view (grad b) w (first_cont P h b) (e.first b)) x
    cases b <;> exact k
  second := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact Filter.Eventually.of_forall
      (congrFun (c.choose_view (hes i j) w (second_cont P h i j) (e.second i j)))
  left b := by
    filter_upwards [c.edge_eq (bank false b) w,e.left b] with p hp hq
    cases b <;> exact hp.trans hq
  right b := by
    filter_upwards [c.edge_eq (bank true b) w,e.right b] with p hp hq
    cases b <;> exact hp.trans hq

theorem smooth : (c.reader a).ScalarSmooth := by
  intro P h
  obtain ⟨w,e⟩ := smooth_jet P h
  exact ⟨_,c.data a P h w e⟩

#print axioms smooth
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
