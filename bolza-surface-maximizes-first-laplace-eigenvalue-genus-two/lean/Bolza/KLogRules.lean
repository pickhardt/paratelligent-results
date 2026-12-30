import KLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Passing from local equalities to traces at the center -/
namespace Bolza.Quasi.Surface.Curv
open Complex Filter Topology Poincare GreenDisk
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

variable {f g : ℂ → ℝ}

theorem trace_congr (e : f =ᶠ[𝓝 (0:ℂ)] g) : GreenDisk.trace f = GreenDisk.trace g := by
  have a (v : ℂ) : dx v f =ᶠ[𝓝 (0:ℂ)] dx v g := by
    filter_upwards [e.eventually_nhds] with z hz
    rw [dx,(show f =ᶠ[𝓝 z] g from hz).fderiv_eq]
    rfl
  have b (v : ℂ) : dx v (dx v f) 0 = dx v (dx v g) 0 := by
    rw [dx,(a v).fderiv_eq]
    rfl
  rw [GreenDisk.trace,b,b,GreenDisk.trace]

theorem trace_add (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    GreenDisk.trace (fun z => f z + g z) = GreenDisk.trace f + GreenDisk.trace g := by
  have e (v : ℂ) : dx v (fun z => f z + g z) =ᶠ[𝓝 (0:ℂ)] (fun z => dx v f z + dx v g z) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with z fz gz
    rw [dx,fderiv_add (fz.differentiableAt (by norm_num)) (gz.differentiableAt (by norm_num))]
    rfl
  have d (v : ℂ) : dx v (dx v (fun z => f z + g z)) 0 = dx v (dx v f) 0 + dx v (dx v g) 0 := by
    rw [dx,(e v).fderiv_eq,fderiv_add (dx_diff v hf) (dx_diff v hg)]
    rfl
  rw [GreenDisk.trace,d,d,GreenDisk.trace,GreenDisk.trace]
  ring

theorem smooth_gap_log {H : ℂ → ℂ} (h : ContDiffAt ℝ 2 H 0) (e : H 0 = 0) :
    ContDiffAt ℝ 2 (fun z => Real.log ‖gap (H z)‖) 0 := by
  have a : ContDiffAt ℝ 2 (fun z => gap (H z)) 0 :=
    contDiffAt_const.sub (h.mul (conjCLE.contDiff.contDiffAt.comp 0 h))
  have nz : gap (H 0) ≠ 0 := by simp [gap,e]
  exact (a.norm ℝ nz).log (norm_ne_zero_iff.mpr nz)

theorem gap_trace_id : GreenDisk.trace (fun z => Real.log ‖gap z‖) = -4 := by
  have a := gap_trace (H:=fun z => z) contDiffAt_id rfl
  rw [D_id,D_id,neg_mul,I_mul_I] at a
  norm_num at a
  exact a

#print axioms trace_add
#print axioms trace_congr
#print axioms smooth_gap_log
#print axioms gap_trace_id
end
end Bolza.Quasi.Surface.Curv
