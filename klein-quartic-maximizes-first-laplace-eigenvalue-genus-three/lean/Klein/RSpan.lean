import RModes

/-! # Extending the scalar curvature identity to finite sums

For a fixed first argument the defect is a continuous linear functional.
Consequently its kernel contains the entire linear span as soon as it
contains each mode. Symmetry gives the same conclusion in the first slot.
-/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Hurwitz DeckFrame Symmetry.Canonical ComplexColumn
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 37000
variable {u : UpperUniformization} {g : ℝ}

namespace Spectrum
variable (s : Spectrum u g)

private def linePair (L : Raw →L[ℝ] Bulk) (z : Raw) : Raw →L[ℝ] ℝ :=
  (innerSL ℝ (L z)).comp L

private def lineDefect (z : Raw) : Raw →L[ℝ] ℝ :=
  ((linePair (hes false false) z + linePair (hes false true) z) +
   (linePair (hes true false) z + linePair (hes true true) z)) -
  (linePair delta z + (linePair (grad false) z + linePair (grad true) z))

private theorem lineEq (z w : Raw) : lineDefect z w = defect z w := rfl

private theorem flipDefect (z w : Raw) : defect z w = defect w z := by
  unfold defect D1 D2
  rw [real_inner_comm (hes false false z), real_inner_comm (hes false true z),
      real_inner_comm (hes true false z), real_inner_comm (hes true true z),
      real_inner_comm (delta z), real_inner_comm (grad false z), real_inner_comm (grad true z)]

private theorem extend (z w : D) (hw : w ∈ smoothSpan s.eigenbasis)
    (e : ∀ m, defect z.val (s.mode m).val = 0) : defect z.val w.val = 0 := by
  let L := (lineDefect z.val).toLinearMap.comp D.subtype
  have k : smoothSpan s.eigenbasis ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact LinearMap.mem_ker.mpr ((lineEq z.val (s.mode m).val).trans (e m))
  exact (lineEq z.val w.val).symm.trans (LinearMap.mem_ker.mp (k hw))

theorem finiteBochner (a : ChamberGauss) (h : s.GradientLaw)
    (w : D) (hw : w ∈ smoothSpan s.eigenbasis) :
    H2 w.val = ‖delta w.val‖^2 + G2 w.val := by
  have k : defect w.val w.val = 0 := by
    apply s.extend w w hw
    intro n
    have e := s.extend (s.mode n) w hw (s.modes a h n)
    exact (flipDefect _ _).trans e
  simpa only [defect,D1,D2,G2,H2,real_inner_self_eq_norm_sq,sub_eq_zero] using k

def scalarInputs (a : ChamberGauss) (b : SobolevBound) (h : s.GradientLaw) :
    ScalarInputs u g := ⟨s,a,b,s.finiteBochner a h⟩

theorem tight (a : ChamberGauss) (b : SobolevBound) (h : s.GradientLaw) :
    2.67793290664785 < g ∧ g < 2.67793290664788 :=
  (s.scalarInputs a b h).tight

#print axioms finiteBochner
#print axioms tight
end Spectrum
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
