import CRBoost
import ARecenter

/-! # The normal charts follow from the lifted geodesic
The same sheet aligning the two lifts of the axis aligns each point of
the oriented normal charts. Projection removes the sheet from the answer.
-/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts.Project Real Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D}

namespace Frames
variable (J : Frames a)
include J

theorem change_upper (x : C.Point) (g : D.Γ) (y : C.Point) (p : Space) :
    upper (J.change x g y p) ↔ upper p := by
  rw [← (J.F x).time,J.eq,(J.T g).time,(J.F y).time]

theorem change_down (x : C.Point) (g : D.Γ) (y : C.Point) (p : Space) (h : upper p) :
    C.proj x (J.change x g y p) = C.proj y p := by
  rw [←J.down x _ ((J.change_upper x g y p).mpr h),J.eq,
    J.over _ _ (((J.F y).time p).mpr h),J.down y p h]

theorem axis_slide (i : ℕ) (s t : ℝ) :
    J.change (C.path i 0) (a.coding.sheet i s) (C.path i s) (ray (t-s) (C.tangent i s)) =
      ray t (C.tangent i 0) := by
  apply (J.F (C.path i 0)).L.injective
  rw [J.eq,J.move,J.frame]
  rfl

theorem chart_slide (i : ℕ) (s : ℝ) (p : V) :
    J.change (C.path i 0) (a.coding.sheet i s) (C.path i s)
      ((chart C.toFamily i s).lift p) =
    (chart C.toFamily i 0).lift (p.1,sinh s * Spline.Axis.time p + cosh s * p.2) := by
  refine AxisShift.upper_ext
    ((J.change_upper _ _ _ _).mpr ((chart C.toFamily i s).sheet p))
    ((chart C.toFamily i 0).sheet _) ?_
  refine AxisShift.spatial (C.speed i 0) (C.speed i s) (s:=s) (τ:=Spline.Axis.time p) (p:=p)
    ?_ ?_
  · intro t
    rw [←J.axis_slide i s t,J.isometry]
    rfl
  · rw [←J.axis_slide i s 0,←J.axis_slide i s 1,J.oriented,zero_sub,sub_eq_add_neg]
    rfl

theorem recenter : Recenter C.toFamily := by
  intro i s p
  have eq := J.change_down (C.path i 0) (a.coding.sheet i s) (C.path i s) _
    ((chart C.toFamily i s).sheet p)
  rw [J.chart_slide] at eq
  exact eq.symm

#print axioms recenter
end Frames
end
end Klein.Pants.Weave.Paving
