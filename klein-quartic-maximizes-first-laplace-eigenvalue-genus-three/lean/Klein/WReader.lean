import WPack
import WEvaluation

/-! Evaluation on closed chambers agrees with any continuous
representative. No global continuity is required for weak derivatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

attribute [local instance] faces_full

theorem volume_norm (z : Bulk) :
    normData μ (fun x => continuousRep z x ^ 2) (‖z‖^2) := by
  have e : (fun x => (z x)^2) =ᵐ[μ] fun x => continuousRep z x ^ 2 := by
    filter_upwards [continuousRep_ae z] with x h using by rw [h]
  exact ⟨(normL2 z).1.congr e,(integral_congr_ae e).symm.trans (normL2 z).2⟩

theorem add_norm {u v : Faces → ℝ} {s t : ℝ} (h : normData μ u s) (k : normData μ v t) :
    normData μ (fun x => u x + v x) (s+t) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

namespace Coding
variable (c : Coding) (a : Laws)

def view (p : Raw →L[ℝ] Bulk) := continuousRep.comp (c.pack p)

def secondV : Bulk →ₗ[ℝ] Faces → Bool → Bool → ℝ where
  toFun z x i j := c.view (hes i j) z x
  map_add' z w := by funext x i j; simp
  map_smul' r z := by funext x i j; simp

def edgeV := (repL2 ν).comp c.encode.symm.toLinearEquiv.toLinearMap

theorem edge_ae (f : Raw →L[ℝ] EdgeL) (z : Bulk) :
    ∀ᵐ p ∂ν, c.edgeV (c.side f z) p = f (c.graph.jet z) p := by
  change ∀ᵐ p ∂ν, repL2 ν (c.encode.symm (c.encode (f (c.graph.jet z)))) p = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact repL2_ae _ _

def reader : ScalarRead (c.domain a) where
  value := c.view valL
  dx := c.view (grad false)
  dy := c.view (grad true)
  hess := c.secondV
  repr := continuousRep
  read := c.edgeV
  isometry := volume_norm
  inclusion _ := Filter.Eventually.of_forall (fun _ => rfl)
  energy z := by
    change normData μ _ (‖couple c.basis (c.pack (grad false) z) (c.pack (grad true) z)‖^2)
    rw [couple_norm]
    exact add_norm (volume_norm _) (volume_norm _)
  second z := by
    change normData μ _ (‖c.hessL z‖^2)
    simp only [hessL,double_apply,couple_norm]
    exact add_norm (add_norm (volume_norm _) (volume_norm _))
      (add_norm (volume_norm _) (volume_norm _))
  laplace z := by
    apply Filter.Eventually.of_forall
    intro x
    change continuousRep (-hes false false (c.graph.jet z) - hes true true (c.graph.jet z)) x =
      -continuousRep (hes false false (c.graph.jet z)) x - continuousRep (hes true true (c.graph.jet z)) x
    rw [map_sub,map_neg,Pi.sub_apply,Pi.neg_apply]
  edgeNorm z := by
    have h := repL2_norm ν (c.encode.symm z)
    rw [LinearIsometryEquiv.norm_map] at h
    exact h

#print axioms reader
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
