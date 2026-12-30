import ZFactor

/-! # Uniqueness by the maximum principle

At a maximum of the difference, both conformal factors use the very
same four sample points. The comparison survives the stencil limit. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal.Hyperbolic
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {α : Measure S}
  {b : DiskAtlas α} {m : S → ℂ} {d : Differential b m}

theorem compare [CompactSpace S] (c e : Hyperbolic d) (sm : ∀ x, ‖m x‖ < 1)
    (y : S) : c.u y ≤ e.u y := by
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn ⟨y,Set.mem_univ _⟩
    (c.continuous.sub e.continuous).continuousOn
  have maxu (z : S) : c.u z - e.u z ≤ c.u x - e.u x := h (Set.mem_univ z)
  have le : c.lap x ≤ e.lap x := by
    refine le_of_tendsto_of_tendsto (c.trace sm x) (e.trace sm x) ?_
    refine Eventually.of_forall fun t => ?_
    unfold stencil
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [maxu (line d x false t),maxu (line d x false (-t)),
      maxu (line d x true t),maxu (line d x true (-t))]
  have dar : 0 < 1 - ‖m x‖^2 := by nlinarith only [sm x,norm_nonneg (m x)]
  have hden := add_le_add_left (mul_le_mul_of_nonneg_right le dar.le) (1:ℝ)
  rw [add_comm,add_comm (1:ℝ),c.pointwise sm x,e.pointwise sm x,
    Coframe.area_eq,Coframe.area_eq] at hden
  have k := le_of_mul_le_mul_right hden dar
  have hx : c.u x ≤ e.u x := by
    apply Real.exp_le_exp.mp
    nlinarith only [k,Real.exp_pos (c.u x),Real.exp_pos (e.u x)]
  linarith only [maxu y,hx]

#print axioms compare
end Conformal.Hyperbolic

open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame
namespace Changed.Factor
variable {u : UpperUniformization} {g : ℝ} {s : ScalarInputs u g} {m : Faces → ℂ}
    {d : Differential (generator s).seed.disks.toDiskAtlas m}

theorem unique (c e : Factor s d) (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1) :
    c = e := by
  have onto_map : Function.Surjective u.placeMap := by
    change Function.Surjective u.data.placePoint
    rw [← u.data.placed]
    exact onto _
  have eq : c.w = e.w := by
    funext y
    obtain ⟨x,rfl⟩ := onto_map y
    exact le_antisymm ((c.metric hm sm).compare (e.metric hm sm) sm x)
      ((e.metric hm sm).compare (c.metric hm sm) sm x)
  cases c
  cases e
  simp only at eq
  cases eq
  rfl

#print axioms unique
end Changed.Factor
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
