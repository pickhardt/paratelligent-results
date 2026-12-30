import XLiftPDE

/-! # Scalar tests on the compact quartic
A reference test is a scalar component of a first mode plus a constant.
The smooth lift of the mode is periodic, so the test descends to the
compact curve pointwise, including on the cuts. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}

theorem descend_scalar (u : UpperUniformization) {v : ℂ → ℝ} (e : Periodic v) :
    ∃ F : KleinCurve → ℝ, ∀ z : ℂ, ‖z‖ < 1 → diskRead u F z = v z := by
  obtain ⟨H,t⟩ := u.disk
  let p : Quotient orbits → ℝ := Quotient.lift (fun x : UnitDisk => v x.val)
    (fun x y r => e _ _ x.property y.property r)
  refine ⟨p ∘ H.symm,fun z hz => ?_⟩
  simp only [diskRead,Function.comp_apply,← t ⟨z,hz⟩,Homeomorph.symm_apply_apply]
  rfl

theorem scalar_read (s : ScalarInputs u g) {f : Faces → ℝ}
    (h : f ∈ Selection.RegularModes.scalar s.analysis.tiling) :
    ∃ F : KleinCurve → ℝ, ContDiffOn ℝ 2 (diskRead u F) (ball 0 1) ∧
      ∀ x : Faces, f x = F (u.placeMap x) := by
  obtain ⟨z,hz,p,c,rfl⟩ := Selection.RegularModes.read h
  obtain ⟨v,d,r,q⟩ := eigen_chart s z hz.1 hz.2
  let k : ℂ → ℝ := fun t => p (v t) + c
  have a : ContDiffOn ℝ 2 k (ball 0 1) := (p.contDiff.comp_contDiffOn d).add contDiffOn_const
  have b : Periodic k := fun x y hx hy hxy => congrArg (fun w => p w + c) (r x y hx hy hxy)
  obtain ⟨F,t⟩ := descend_scalar u b
  refine ⟨F,a.congr (fun z hz => t z (mem_ball_zero_iff.mp hz)),fun x => ?_⟩
  have w : s.analysis.tiling.eval.val z x = v (place x.1 x.2.val) := q.value x
  dsimp only
  rw [w]
  exact (t _ (place_in x.1 x.2.property.1)).symm

#print axioms scalar_read
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
