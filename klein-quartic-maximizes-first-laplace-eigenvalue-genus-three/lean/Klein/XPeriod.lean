import XTravel
import XMotion

/-! # The terminal wall is the starting wall after translation

At both ends the wall is traversed forwards. Its two arclength
origins differ by the total length, so the change of origin is a
single boost. The identity holds on the full disk. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

private theorem forward_run (n : ℕ) (hn : backwards n = false) {z : ℂ} (h : ‖z‖ < 1) :
    (run n).atZ z = (boost (mark n)).atZ z := by
  rw [run,Motion.comp_apply _ _ h,offset,hn]
  simp [reversal,Motion.atZ]

private theorem start_run {z : ℂ} (h : ‖z‖ < 1) : (run 0).atZ z = z := by
  rw [forward_run 0 rfl h,mark_zero]
  simp [boost,Motion.atZ]

private theorem start_inverse {z : ℂ} (h : ‖z‖ < 1) :
    (straighten (pathWall 0)).atZ ((intoWall 0).atZ z) = z := by
  have e := intoWall_eq 0 h
  have q := (intoWall 0).maps h
  rw [Motion.comp_apply _ _ q,start_run ((straighten (pathWall 0)).maps q)] at e
  exact e

theorem period_disk {z : ℂ} (h : ‖z‖ < 1) :
    ((travelMotion 18).comp (boost (mark 18))).atZ z = (travelMotion 0).atZ z := by
  have r := (boost (mark 18)).maps h
  have a : pathWall 18 = pathWall 0 := by rw [pathWall,pathWall,path_cycle.1]
  have b : chartMotion 18 = chartMotion 0 := by
    have e : pathFace 18 = pathFace 0 := congrArg faceOf (Fin.ext path_cycle.1)
    rw [chartMotion,chartMotion,e]
  rw [Motion.comp_apply _ _ h,travelMotion,travelMotion,Motion.comp_apply _ _ r,
    Motion.comp_apply _ _ h,b]
  apply congrArg (chartMotion 0).atZ
  have q := (intoWall 0).maps h
  apply ((run 18).comp (straighten (pathWall 18))).injective_at ((intoWall 18).maps r) q
  rw [intoWall_eq 18 r,Motion.comp_apply _ _ q,a,start_inverse h,
    forward_run 18 (path_cycle.2.trans rfl) h]

theorem period_eq :
    (travelMotion 18).comp (boost (mark 18)) = travelMotion 0 := by
  have e : ((travelMotion 18).comp (boost (mark 18))).atZ =ᶠ[𝓝 0] (travelMotion 0).atZ := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds
      (by simp : ‖id (0:ℂ)‖ < 1))] with z hz
    exact period_disk hz
  refine motion_eq _ _ (by simp : ‖(0:ℂ)‖ < 1) e.self_of_nhds one_ne_zero ?_
  rw [e.fderiv_eq]

#print axioms period_eq
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
