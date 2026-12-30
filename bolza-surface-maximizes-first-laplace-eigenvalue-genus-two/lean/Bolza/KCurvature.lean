import KCompatible
import KScale
import KLogRules
import KDet
import KFluxTrace
import KCodazzi

/-! # Curvature from the marked disk equation

Let F be the forward change and H its local inverse. In the target
coordinate w the logarithmic norm of (∂F)(H(w))(1-|H(w)|²)² can be
differentiated in two ways. Their difference is precisely the signed
Jacobian of H. No curvature tensor is part of the input.
-/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology Poincare Complex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 21000

variable {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (a : SmoothCharts p r) (c : Tube.Centered p) (d : Tube.Centered r)
    {b : X → ℂ} {u : X → ℝ}

include a c d in
theorem inverse_density (reg : FrameRegular c b) (symm : Codazzi c b)
    (hu : C2 p u) (m : Change p r b u) (x : X) :
    1 + lap r u x = ‖D (-I) (back a x) 0‖^2 - ‖D I (back a x) 0‖^2 := by
  have h := flux_trace (back_zero a x) (a.disk_smooth x) (back_smooth a x)
    (disk_right a d x) (z_ne a d m x) (disk_equation a c d m x).1
    (codazzi_disk c reg symm x)
  have U : ∀ y, ContDiffAt ℝ 2 (u ∘ r y) 0 := GreenDisk.disk_two (m.transfer hu)
  have g := smooth_gap_log (H:=fun w => w) contDiffAt_id rfl
  have k := smooth_gap_log (back_smooth a x) (back_zero a x)
  rw [trace_congr (scale_germ a c d m x),trace_add ((U x).add g) k,trace_add (U x) g,
    gap_trace_id,gap_trace (back_smooth a x) (back_zero a x)] at h
  rw [lap_disk U]
  linarith only [h]

include a c d in
theorem identity (reg : FrameRegular c b) (symm : Codazzi c b)
    (hu : C2 p u) (m : Change p r b u) (x : X) :
    Deformation.jac (b x) (u x) * (1 + lap r u x) = 1 := by
  rw [inverse_density a c d reg symm hu m]
  exact det_product a d m x

include a d in
theorem laws : Nonempty (CurvatureLaws c r) := by
  apply compatible a c d
  intro b u _ reg symm hu m x
  exact identity a c d reg symm hu m x

#print axioms inverse_density
#print axioms identity
#print axioms laws
end
end Bolza.Quasi.Surface.Curv
