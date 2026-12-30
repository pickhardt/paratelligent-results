import WStokesChain
import WBochnerChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The scalar Green identity in Euclidean coordinates

For real functions u,f the real part of ∂̄(u ∂f) is one quarter
of the sum of the gradient pairing and u times the Hessian trace.
Only this real component occurs in the Stokes integral.
-/
namespace Bolza.Quasi.Surface.GreenDisk
open Poincare Complex Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def lift (f : ℂ → ℝ) : ℂ → ℂ := fun z => f z
def flux (u f : ℂ → ℝ) : ℂ → ℂ := fun z => lift u z * D (-I) (lift f) z

def dx (v : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z v
def trace (f : ℂ → ℝ) : ℝ := dx 1 (dx 1 f) 0 + dx I (dx I f) 0

variable {u f : ℂ → ℝ} {z : ℂ}

theorem smooth_lift {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (lift f) z :=
  ofRealCLM.contDiff.contDiffAt.comp z h

theorem lift_diff (h : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (lift f) z :=
  ofRealCLM.differentiableAt.comp z h

theorem D_lift (k : ℂ) (h : DifferentiableAt ℝ f z) :
    D k (lift f) z = ((dx 1 f z : ℂ) + k * (dx I f z : ℂ)) * (1/2) := by
  have d : HasFDerivAt (lift f) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt
  rw [D,d.fderiv]
  rfl

theorem D_smooth (k : ℂ) {F : ℂ → ℂ} (hf : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 1 (D k F) z := by
  have a := hf.fderiv_right (m:=1) (by norm_num)
  exact ((a.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (a.clm_apply contDiffAt_const))).mul contDiffAt_const

theorem smooth (hu : ContDiffAt ℝ 1 u z) (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (flux u f) z :=
  (smooth_lift hu).mul (D_smooth (-I) (smooth_lift hf))

theorem dx_diff (v : ℂ) (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (dx v f) z :=
  ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply
    (differentiableAt_const v)

private theorem D_D (hf : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    fderiv ℝ (D (-I) (lift f)) 0 v =
      ((dx v (dx 1 f) 0 : ℂ) + (-I) * (dx v (dx I f) 0 : ℂ)) * (1/2) := by
  have e : D (-I) (lift f) =ᶠ[𝓝 0] fun w =>
      (lift (dx 1 f) w + (-I) * lift (dx I f) w) * (1/2) := by
    filter_upwards [hf.eventually (by norm_num)] with w hw
    exact D_lift _ (hw.differentiableAt (by norm_num))
  have a : HasFDerivAt (lift (dx 1 f)) (ofRealCLM.comp (fderiv ℝ (dx 1 f) 0)) 0 :=
    ofRealCLM.hasFDerivAt.comp (0:ℂ) (dx_diff 1 hf).hasFDerivAt
  have b : HasFDerivAt (lift (dx I f)) (ofRealCLM.comp (fderiv ℝ (dx I f) 0)) 0 :=
    ofRealCLM.hasFDerivAt.comp (0:ℂ) (dx_diff I hf).hasFDerivAt
  rw [e.fderiv_eq,fderiv_mul_const ((lift_diff (dx_diff 1 hf)).add
    ((lift_diff (dx_diff I hf)).const_mul (-I))),fderiv_add (lift_diff (dx_diff 1 hf))
    ((lift_diff (dx_diff I hf)).const_mul (-I)),fderiv_const_mul (lift_diff (dx_diff I hf))]
  rw [a.fderiv,b.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [mul_comm (1/2:ℂ)]
  rfl

theorem trace_identity (hf : ContDiffAt ℝ 2 f 0) :
    4 * (D I (D (-I) (lift f)) 0).re = trace f := by
  rw [D,D_D hf,D_D hf]
  simp [trace,Complex.mul_re,Complex.mul_im]
  ring

theorem directional {v : ℂ} (hv : HasFDerivAt u (innerSL ℝ v) 0) :
    dx 1 u 0 = v.re ∧ dx I u 0 = v.im := by
  simp [dx,hv.fderiv,innerSL_apply,Complex.inner]

theorem local_divergence {v w : ℂ} (hf : ContDiffAt ℝ 2 f 0)
    (hv : HasFDerivAt u (innerSL ℝ v) 0) (hw : HasFDerivAt f (innerSL ℝ w) 0) :
    4 * (D I (flux u f) 0).re = ⟪v,w⟫_ℝ + u 0 * trace f := by
  unfold flux
  rw [D_mul I (lift_diff hv.differentiableAt)
    (D_diff (-I) (smooth_lift hf)),D_lift (-I) hw.differentiableAt,
    D_lift I hv.differentiableAt,(directional hv).1,(directional hv).2,
    (directional hw).1,(directional hw).2,← trace_identity hf]
  simp [lift,Complex.mul_re,Complex.mul_im,Complex.inner]
  ring

#print axioms local_divergence
end
end Bolza.Quasi.Surface.GreenDisk
