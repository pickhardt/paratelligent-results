import XLiftField
import NPIsometry

/-! # Interior derivatives in a smooth chart

The jet determines an L² class on each chamber. A smooth extension
gives a continuous representative of its first derivative, so the
evaluation rule recovers the chart gradient even at boundary points. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Broken Hurwitz
attribute [local instance] faces_full

theorem gradient_view {c : Coding} {w : ColumnSpace Bulk} {P : Field}
    (h : SmoothChart c w P) (d : ChartSmooth P) (z : Faces) (b : Bool) :
    joinFields (c.view (grad b)) w z = Standard.gradient (P z.1) z.2.val b := by
  have r := (sector_radius z.2.property).trans_lt (by norm_num : (0.301:ℝ) < 0.4)
  have l := (d.at_point z.1 (r.trans (by norm_num : (0.4:ℝ) < 1))).differentiableAt (by norm_num)
  apply assemble_ext
  intro j
  obtain ⟨Q,q,a,e⟩ := h j
  have v : c.view (grad b) (w j) = fun x : Faces => rgradient (Q x.1) x.2.val b :=
    continuousRep_eq _ (first_cont Q q b) (a.first b)
  rw [take_join,v,take_gradient_at j l]
  simp only [rgradient,rpartialLine]
  apply congrArg (factor z.2.val * ·)
  apply Filter.EventuallyEq.deriv_eq
  have t : ‖Jet.along z.2.val b 0‖ < 0.4 := by simpa [Jet.along] using r
  filter_upwards [(Jet.affine z.2.val (Jet.direction b)).continuousAt.norm.eventually
    (gt_mem_nhds t)] with s hs
  exact e _ _ hs

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

theorem gradient_at {w : ColumnSpace Bulk} {P : Field} (h : SmoothChart s.coding w P)
    (d : ChartSmooth P) (z : Faces) :
    s.analysis.tiling.eval.dx w z = Standard.gradient (P z.1) z.2.val false ∧
    s.analysis.tiling.eval.dy w z = Standard.gradient (P z.1) z.2.val true :=
  ⟨gradient_view h d z false,gradient_view h d z true⟩

theorem gradient_ae {P : Field} (h : SmoothChart s.coding s.analysis.tiling.projected P)
    (d : ChartSmooth P) (i : Fin 8) :
    ∀ᵐ z ∂μ,
      s.analysis.tiling.eval.dx s.analysis.tiling.projected z i =
        (Standard.gradient (P z.1) z.2.val false) i ∧
      s.analysis.tiling.eval.dy s.analysis.tiling.projected z i =
        (Standard.gradient (P z.1) z.2.val true) i := by
  apply Filter.Eventually.of_forall
  intro z
  rw [(gradient_at s h d z).1,(gradient_at s h d z).2]
  exact ⟨rfl,rfl⟩

#print axioms gradient_at
#print axioms gradient_ae

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

