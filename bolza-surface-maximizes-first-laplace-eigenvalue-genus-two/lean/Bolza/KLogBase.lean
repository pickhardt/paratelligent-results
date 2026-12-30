import JLocalBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The trace of the logarithm of a norm

Rotate the nonvanishing germ by a constant unit so its value lies on
the positive real axis. The real part of the resulting local logarithm
is exactly log of the norm. Its mixed derivative gives the Hessian trace.
-/
namespace Bolza.Quasi.Surface.Curv
open Complex Filter Topology Poincare GreenDisk
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

variable {f : ℂ → ℂ}

private theorem second_re (h : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    dx v (dx v (fun z => (f z).re)) 0 =
      (fderiv ℝ (fderiv ℝ f) 0 v v).re := by
  have e : dx v (fun z => (f z).re) =ᶠ[𝓝 (0:ℂ)]
      reCLM ∘ (fun z => fderiv ℝ f z v) := by
    filter_upwards [h.eventually (by norm_num)] with z hz
    change fderiv ℝ (reCLM ∘ f) z v = _
    rw [(reCLM.hasFDerivAt.comp z (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  have d := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  rw [dx,e.fderiv_eq,(reCLM.hasFDerivAt.comp 0 (d.clm_apply (differentiableAt_const v)).hasFDerivAt).fderiv,
    fderiv_clm_apply d (differentiableAt_const v)]
  simp [fderiv_const]

private theorem dir_bar (h : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    fderiv ℝ (D I f) 0 v =
      (fderiv ℝ (fderiv ℝ f) 0 v 1 + I * fderiv ℝ (fderiv ℝ f) 0 v I) * (1/2) := by
  have d := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have dir (u : ℂ) := d.clm_apply (differentiableAt_const u)
  unfold D
  rw [fderiv_mul_const ((dir 1).add ((dir I).const_mul I)),
    fderiv_add (dir 1) ((dir I).const_mul I),fderiv_const_mul (dir I),
    fderiv_clm_apply d (differentiableAt_const 1),
    fderiv_clm_apply d (differentiableAt_const I)]
  simp [fderiv_const]
  ring

theorem trace_re (h : ContDiffAt ℝ 2 f 0) :
    GreenDisk.trace (fun z => (f z).re) = 4 * (D (-I) (D I f) 0).re := by
  rw [GreenDisk.trace,second_re h,second_re h,D,dir_bar h,dir_bar h,
    h.isSymmSndFDerivAt (by simp) 1 I]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem log_trace (hf : ContDiffAt ℝ 2 f 0) (hn : f 0 ≠ 0) :
    GreenDisk.trace (fun z => Real.log ‖f z‖) =
      4 * (D (-I) (fun z => D I f z / f z) 0).re := by
  let a : ℂ := (‖f 0‖ : ℂ) / f 0
  have ha : ‖a‖ = 1 := by
    rw [show a = _ / _ from rfl,norm_div]
    simp [hn]
  have an := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  let g : ℂ → ℂ := fun z => a * f z
  have hg : ContDiffAt ℝ 2 g 0 := contDiffAt_const.mul hf
  have m : g 0 ∈ slitPlane := by
    unfold g a
    rw [div_mul_cancel₀ _ hn,ofReal_mem_slitPlane]
    exact norm_pos_iff.mpr hn
  have hs : ContDiffAt ℝ 2 (Complex.log ∘ g) 0 :=
    ((Complex.contDiffAt_log m (n:=2)).restrict_scalars ℝ).comp 0 hg
  have e : D I (Complex.log ∘ g) =ᶠ[𝓝 0] (fun z => D I f z / f z) := by
    filter_upwards [hf.eventually (by norm_num),hg.continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds m)] with z hz hm
    have df := hz.differentiableAt (by norm_num)
    have dg : DifferentiableAt ℝ g z := df.const_mul _
    have d := (Complex.hasDerivAt_log (show g z ∈ slitPlane from hm)).comp_hasFDerivAt z dg.hasFDerivAt
    calc
      D I (Complex.log ∘ g) z = (g z)⁻¹ * D I g z := by
        simp only [D,d.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := by
        unfold g
        rw [D_mul I (differentiableAt_const a) df,D_const]
        simp only [mul_zero,add_zero,mul_inv_rev,← mul_assoc]
        rw [mul_assoc (f z)⁻¹,inv_mul_cancel₀ an,mul_one,div_eq_inv_mul]
  have r : (fun z => Real.log ‖f z‖) = (fun z => ((Complex.log ∘ g) z).re) := by
    funext z
    simp [g,Complex.log_re,ha]
  rw [r,trace_re hs,Crossing.DiskOps.D_at _ e]

#print axioms log_trace
end
end Bolza.Quasi.Surface.Curv
