import HScalarPolar

/-! # First and second polar derivatives

The same real Hessian controls derivatives along the radial geodesic
and the angular circle. The first-order terms are the accelerations of
these two paths in the Euclidean chart. -/
namespace Bolza.Quasi.Surface.PolarDisk
open Filter Topology Metric Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def value (f : ℂ → ℝ) (t θ : ℝ) := f (P t θ)
def slope (f : ℂ → ℝ) (t θ : ℝ) := fderiv ℝ f (P t θ) (K t • E θ)
def accel (f : ℂ → ℝ) (t θ : ℝ) :=
  H f (P t θ) (K t • E θ) (K t • E θ) + fderiv ℝ f (P t θ) ((-K t * R t) • E θ)
def tang (f : ℂ → ℝ) (t θ : ℝ) := fderiv ℝ f (P t θ) (R t • J θ)
def turn2 (f : ℂ → ℝ) (t θ : ℝ) :=
  H f (P t θ) (R t • J θ) (R t • J θ) + fderiv ℝ f (P t θ) (R t • (-E θ))

variable {f g : ℂ → ℝ} (law : DiskEquation f g)
include law

theorem smooth (t θ : ℝ) : ContDiffAt ℝ 2 f (P t θ) := (disk_eq law (insideP t θ)).1

theorem d_value (t θ : ℝ) : HasDerivAt (fun y => value f y θ) (slope f t θ) t :=
  ((smooth law t θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (Pr t θ)

theorem d_slope (t θ : ℝ) : HasDerivAt (fun y => slope f y θ) (accel f t θ) t := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) (P t θ) := (smooth law t θ).fderiv_right (by norm_num)
  exact ((d.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t
    (Pr t θ)).clm_apply ((dK t).smul_const _)

theorem d_tang (t θ : ℝ) : HasDerivAt (tang f t) (turn2 f t θ) θ := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) (P t θ) := (smooth law t θ).fderiv_right (by norm_num)
  exact ((d.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt θ
    (Pa t θ)).clm_apply ((dJ θ).const_smul _)

theorem c_value (t : ℝ) : Continuous (value f t) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (smooth law t θ).continuousAt.comp (Pa t θ).continuousAt

theorem c_grad : Continuous (fun u : ℝ × ℝ => fderiv ℝ f (P u.1 u.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) (P u.1 u.2) :=
    (smooth law u.1 u.2).fderiv_right (by norm_num)
  exact d.continuousAt.comp (f:=Function.uncurry P) (x:=u) cP.continuousAt

theorem c_H : Continuous (fun u : ℝ × ℝ => H f (P u.1 u.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) (P u.1 u.2) :=
    (smooth law u.1 u.2).fderiv_right (by norm_num)
  have a : ContDiffAt ℝ 0 (H f) (P u.1 u.2) := d.fderiv_right (by norm_num)
  exact a.continuousAt.comp (f:=Function.uncurry P) (x:=u) cP.continuousAt

theorem c_slope : Continuous (Function.uncurry (slope f)) :=
  (c_grad law).clm_apply ((cK.comp continuous_fst).smul (cE.comp continuous_snd))

theorem c_accel : Continuous (Function.uncurry (accel f)) := by
  have k : Continuous (fun u : ℝ × ℝ => K u.1 • E u.2) :=
    (cK.comp continuous_fst).smul (cE.comp continuous_snd)
  exact (((c_H law).clm_apply k).clm_apply k).add ((c_grad law).clm_apply
    (((cK.comp continuous_fst).neg.mul (cR.comp continuous_fst)).smul (cE.comp continuous_snd)))

theorem c_turn2 (t : ℝ) : Continuous (turn2 f t) := by
  have k : Continuous (fun θ => R t • J θ) := continuous_const.smul cJ
  have v : Continuous (fun θ : ℝ => (t,θ)) := continuous_const.prodMk continuous_id
  exact ((((c_H law).comp v).clm_apply k).clm_apply k).add
    (((c_grad law).comp v).clm_apply (continuous_const.smul cE.neg))

#print axioms c_accel
end
end Bolza.Quasi.Surface.PolarDisk
