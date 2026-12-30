import AComplete
import AAtlas

/-! # The complete projected line and its orientation -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

attribute [local instance] Sheets.grp
open Project

namespace Development
variable {d : Sheets a} (D : Development d)

theorem sign (x : a.Point) (g : d.G) (y : a.Point) (u v : V) (h : det u v ≠ 0) :
    0 < det (D.rot x g y u) (D.rot x g y v) * det u v := by
  rw [rot,rot,Project.orient,D.volume,mul_assoc,←sq]
  exact mul_pos (D.above x g y).2 (sq_pos_of_ne_zero h)

theorem project_line (x : a.Point) (g : d.G) (n : ℕ) (s : ℝ) {z : V}
    (h : upper (Cycles.liftPoint z)) (b : ℝ)
    (e : z = xy (D.pos x g (a.path n s)) + b • D.rot x g (a.path n s) (a.tangent n s)) :
    ∃ t, a.path n t = a.proj x (Cycles.liftPoint z) := by
  obtain ⟨t,k⟩ := Project.complete (D.above x g (a.path n s)) h (D.normal _ _ _ _)
    (D.norm _ _ _ _ (a.speed n s)) ((back_xy h).trans e)
  have v := D.travel x g n s (s+t)
  rw [add_sub_cancel_left] at v
  exact ⟨s+t,by rw [k,← v,D.project]⟩

#print axioms project_line
end Development
end
end Klein.Primitive.Lifted.Darts
