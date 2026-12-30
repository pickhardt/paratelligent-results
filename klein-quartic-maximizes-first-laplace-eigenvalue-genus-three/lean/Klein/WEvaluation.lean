import WProjections
import WContinuous
import WSupport
import WWeight
import WHilbert
import VGraph

/-! For values on the closed cut, continuous representatives convert
almost-everywhere naturality into identities at every point of each face. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
attribute [local instance] faces_full

def ContinuousValues : Prop :=
  ∀ w : D, ∃ f : Faces → ℝ, Continuous f ∧ ∀ᵐ x ∂μ, valL w.val x = f x

theorem value_ae (w : D) : ∀ᵐ x ∂μ, continuousRep (valL w.val) x = valL w.val x :=
  continuousRep_ae _

theorem value_cont (v : ContinuousValues) (w : D) :
    Continuous (continuousRep (valL w.val)) := by
  obtain ⟨f,c,h⟩ := v w
  rw [continuousRep_eq _ c h]
  exact c

theorem move_preserving (k : Symmetry.G) : MeasurePreserving (moveFace k) μ μ :=
  chamber.iso ((slides.rel k).symm)

theorem move_cont (k : Symmetry.G) : Continuous (moveFace k) :=
  ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd)

theorem move_value (v : ContinuousValues) (w z : D) (k : Symmetry.G)
    (h : ∀ᵐ x ∂μ, valL w.val (moveFace k x) = valL z.val x) :
    ∀ x, continuousRep (valL w.val) (moveFace k x) = continuousRep (valL z.val) x := by
  have e : (continuousRep (valL w.val)) ∘ moveFace k =ᵐ[μ] continuousRep (valL z.val) := by
    filter_upwards [h,(move_preserving k).quasiMeasurePreserving.ae (value_ae w),value_ae z]
      with x h e f
    exact e.trans (h.trans f.symm)
  exact congrFun (Measure.eq_of_ae_eq e ((value_cont v w).comp (move_cont k)) (value_cont v z))

#print axioms value_ae
#print axioms move_value
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
