import WStore
import WDiv

/-! Assemble the operators on actual L² classes. Both divergence
certificates now use the fixed radial pole and the scalar Green laws. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

namespace Coding
variable (c : Coding) (a : Laws)

def domain : Domain Bulk μ ν where
  u := c.pack valL
  d := c.gradL
  dd := c.hessL
  lap := c.pack delta
  left := c.side (bank false false)
  right := c.side (bank true false)
  nl := c.side (bank false true)
  nr := c.side (bank true true)
  p := c.both false
  q := c.allD
  pythagoras x := by rw [both,double_apply,couple_norm]
  frame := c.frame_bound
  pole := pole
  scalar x := scalarDiv c.basis _ _ _ _ _ _ (c.both_norm x false) (a.field (c.graph.index x))
  gradient x := gradDiv c.basis _ _ _ _ _ _ _ _ _ _ _ (c.allD_norm x) (a.gradient (c.graph.index x))
  parts := c.green a
  bochner := c.bochner

theorem global_iff_matches (x : Bulk) :
    (c.domain a).calculus.global x ↔ Matches (c.graph.jet x) := by
  change ((c.side (bank false false) - c.side (bank true false)) x = 0 ∧
    (c.side (bank false true) - c.side (bank true true)) x = 0) ↔ _
  rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero,sub_eq_zero,side_apply,
    side_apply,side_apply,side_apply,c.encode.injective.eq_iff,c.encode.injective.eq_iff]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

theorem faithful : Function.Injective (c.domain a).u := by
  intro x y e
  exact c.graph.index.injective (c.graph.closed_jet e)

theorem shifted (f : Bulk) : ∃ x, (c.domain a).calculus.global x ∧
    (c.domain a).u x + (c.domain a).lap x = f := by
  obtain ⟨w,hw,sw⟩ := c.graph.solve f
  refine ⟨c.graph.index.symm w,(c.global_iff_matches a _).mpr ?_,?_⟩
  · rw [Graph.index_eq]
    exact hw
  · change valL (c.graph.jet _) + delta (c.graph.jet _) = f
    rw [Graph.index_eq]
    exact sw

#print axioms domain
#print axioms shifted
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
