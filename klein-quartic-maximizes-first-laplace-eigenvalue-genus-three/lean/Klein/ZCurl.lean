import ZScale
/-! # Curl in the dual frame
At the origin of a centered chart the two column derivatives agree.
The terms which would otherwise differentiate the moving frame cancel. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal
open ComplexTest.Cartan
variable {a b p : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}


theorem wedge_diff (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    DifferentiableAt ℝ (fun w => wedge (a w) (b w)) z :=
  ((Complex.reCLM.differentiableAt.comp z ha).mul
    (Complex.imCLM.differentiableAt.comp z hb)).sub
  ((Complex.imCLM.differentiableAt.comp z ha).mul
    (Complex.reCLM.differentiableAt.comp z hb))

theorem vx_diff (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (j : wedge (a z) (b z) ≠ 0) : DifferentiableAt ℝ (vx a b) z := by
  have d := wedge_diff ha hb
  have nz : (fun t => wedge (a t) (b t)) z ≠ 0 := j
  have x : DifferentiableAt ℝ (fun t => (vx a b t).re) z :=
    by simpa only [vx,vy,div_eq_mul_inv,Function.comp_def] using (Complex.imCLM.differentiableAt.comp z hb).mul (d.inv nz)
  have y : DifferentiableAt ℝ (fun t => (vx a b t).im) z :=
    by simpa only [vx,vy,div_eq_mul_inv,Function.comp_def] using (Complex.imCLM.differentiableAt.comp z ha).neg.mul (d.inv nz)
  have e : vx a b = fun t => (vx a b t).re • (1:ℂ) + (vx a b t).im • Complex.I := by
    funext t; simp [Complex.real_smul]
  rw [e]
  exact (x.smul (differentiableAt_const (1:ℂ))).add (y.smul (differentiableAt_const Complex.I))

theorem vy_diff (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (j : wedge (a z) (b z) ≠ 0) : DifferentiableAt ℝ (vy a b) z := by
  have d := wedge_diff ha hb
  have nz : (fun t => wedge (a t) (b t)) z ≠ 0 := j
  have x : DifferentiableAt ℝ (fun t => (vy a b t).re) z :=
    by simpa only [vx,vy,div_eq_mul_inv,Function.comp_def] using (Complex.reCLM.differentiableAt.comp z hb).neg.mul (d.inv nz)
  have y : DifferentiableAt ℝ (fun t => (vy a b t).im) z :=
    by simpa only [vx,vy,div_eq_mul_inv,Function.comp_def] using (Complex.reCLM.differentiableAt.comp z ha).mul (d.inv nz)
  have e : vy a b = fun t => (vy a b t).re • (1:ℂ) + (vy a b t).im • Complex.I := by
    funext t; simp [Complex.real_smul]
  rw [e]
  exact (x.smul (differentiableAt_const (1:ℂ))).add (y.smul (differentiableAt_const Complex.I))

theorem slope_diff {V : ℂ → ℂ} (hu : ContDiffAt ℝ 2 u z)
    (d : DifferentiableAt ℝ V z) : DifferentiableAt ℝ (slope u V) z :=
  ((show ContDiffAt ℝ 1 (fderiv ℝ u) z from
    hu.fderiv_right (by norm_num)).differentiableAt le_rfl).clm_apply d

theorem slope_eq {V : ℂ → ℂ} (hu : ContDiffAt ℝ 2 u z)
    (d : DifferentiableAt ℝ V z) (v : ℂ) :
    fderiv ℝ (slope u V) z v = fderiv ℝ u z (fderiv ℝ V z v) + secondAt u z v (V z) := by
  have l := (show ContDiffAt ℝ 1 (fderiv ℝ u) z from
    hu.fderiv_right (by norm_num)).differentiableAt le_rfl
  exact DFunLike.congr_fun (l.hasFDerivAt.clm_apply d.hasFDerivAt).fderiv v

theorem d_spin (hp : DifferentiableAt ℝ p z) (v : ℂ)
    (dx : DifferentiableAt ℝ (slope u (vx a b)) z)
    (dy : DifferentiableAt ℝ (slope u (vy a b)) z) :
    HasDerivAt (spinTerm u a b p ∘ Cartan.path z v)
      ((fderiv ℝ p z v).im * slope u (vx a b) z + (p z).im * fderiv ℝ (slope u (vx a b)) z v -
       ((fderiv ℝ p z v).re * slope u (vy a b) z + (p z).re * fderiv ℝ (slope u (vy a b)) z v)) 0 := by
  have f := on_line hp v
  have e := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 f).mul (on_line dx v)).sub
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 f).mul (on_line dy v))
  simpa only [Function.comp_def,Cartan.path,zero_smul,add_zero,Complex.imCLM_apply,
    Complex.reCLM_apply,spinTerm] using e

def traceLap (u : ℂ → ℝ) (a b : ℂ → ℂ) :=
  fderiv ℝ (slope u (vx a b)) 0 (vx a b 0) + fderiv ℝ (slope u (vy a b)) 0 (vy a b 0)

theorem trace_eq (hu : ContDiffAt ℝ 2 u 0) (ha : DifferentiableAt ℝ a 0)
    (hb : DifferentiableAt ℝ b 0) (j : wedge (a 0) (b 0) ≠ 0)
    (tor : fderiv ℝ b 0 1 = fderiv ℝ a 0 Complex.I) :
    _root_.deriv (spinTerm u a b b ∘ Cartan.path 0 1) 0 -
      _root_.deriv (spinTerm u a b a ∘ Cartan.path 0 Complex.I) 0 =
        wedge (a 0) (b 0) * traceLap u a b := by
  have dx := slope_diff hu (vx_diff ha hb j)
  have dy := slope_diff hu (vy_diff ha hb j)
  rw [(d_spin hb 1 dx dy).deriv,(d_spin ha Complex.I dx dy).deriv,tor,traceLap,
    resolve _ (vx a b 0),resolve _ (vy a b 0)]
  simp only [vx,vy]
  field_simp
  ring

#print axioms trace_eq
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
