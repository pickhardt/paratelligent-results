import TwentyHead
import TwentyCover

/-! # Locating a neighboring disk center in the first chart

At a common point of two word charts, transport the second disk's
center back through the two local isometries. It remains at the
same coordinate radius and belongs to the finite orbit of o. -/

namespace Bolza.Quasi.Mirrors.Frame
open MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p)
include h centered

theorem across (u v : Word) (z w : ℂ) (hw : ‖w‖^2 ≤ 0.23)
    (e : f.act u (p o z) = f.act v (p o w)) :
    ∃ t : ℂ, ‖t‖^2 ≤ 0.23 ∧ f.act u (p (p o z) t) = f.act v o ∧
      p (p o z) t ∈ f.closed o := by
  have b : ‖w‖ < 1 := by nlinarith
  obtain ⟨r,hr,move⟩ := centered.move o w (by rw [mem_ball,dist_zero_right]; exact b)
  have back := move 0 (mem_ball_self one_pos)
  rw [zero_sub,mul_zero,sub_zero,div_one,centered.center] at back
  obtain ⟨A,ha⟩ := local_word h centered u (p o z)
  obtain ⟨B,hb⟩ := local_word h centered v (p o w)
  let t := A.symm (B (r * -w))
  have n : ‖r * -w‖ = ‖w‖ := by rw [norm_mul,norm_neg,hr,one_mul]
  have nt : ‖t‖ = ‖w‖ := by unfold t; rw [A.symm.norm_map,B.norm_map,n]
  have eq : f.act u (p (p o z) t) = f.act v o := by
    rw [ha _ (nt.trans_lt b),e,show A t = B (r * -w) from A.apply_symm_apply _,
      ← hb _ (n.trans_lt b),back]
  refine ⟨t,by rwa [nt],eq,?_⟩
  have rel := h.relations (onto_center centered o)
  have mem : f.act v o ∈ f.closed (p (p o z) t) :=
    ⟨Flag.normal u,(reduce rel _ _).symm.trans eq⟩
  obtain ⟨k,hk⟩ := reverse rel mem
  exact ⟨Flag.normal (Flag.word k ++ v),(reduce rel _ _).symm.trans ((f.act_append _ _ _).trans hk)⟩

#print axioms across
end
end Bolza.Quasi.Mirrors.Frame
