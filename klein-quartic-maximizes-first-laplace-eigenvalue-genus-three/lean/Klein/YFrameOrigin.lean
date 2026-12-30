import KleinTensors

/-! # The derivative of a centered face chart
The centered motion sends the origin to the placed face point.
The derivative of the chamber coordinate change there is twice
the length factor, so a unit tangent is represented by a half-speed ray. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}

theorem frame_site_at (s : ScalarInputs u g) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) :
    ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ (direct (item x.1).sign z) =
    place x.1 ((Hurwitz.centered x.2.val).atZ z) := by
  let b := u.data.edge.metric.projection s.analysis.standard
  change ((b.chambers s.analysis.standard).layout.frame x).atZ
    (direct (s.analysis.tiling.light x) z) = _
  rw [Layout.frame_site _ x hz,b.site_eq _ x _ hz]
  change place x.1 ((Hurwitz.centered (diskCoord (chamber.pointAt x))).atZ z) = _
  rw [Standard.trial x]

theorem frame_at (s : ScalarInputs u g) (x : Faces) :
    ((s.analysis.realized u).tiling.chambers.layout.frame x).origin = place x.1 x.2.val := by
  have h := frame_site_at s x (z:=0) (by simp)
  rw [map_zero,Motion.zero,Motion.zero,show (Hurwitz.centered x.2.val).origin = x.2.val from
    if_pos x.2.property.1] at h
  exact h

open private tangent from XMotion
private theorem chamber_scale (z : ℂ) (hz : ‖z‖ < 1) (v : ℂ) :
    fderiv ℝ (Hurwitz.centered z).atZ 0 ((1/2:ℝ) • v) = factor z • v := by
  rw [tangent _ (by simp), (Hurwitz.centered z).center_deriv.deriv, centered_phase,
    show (Hurwitz.centered z).origin = z from if_pos hz,
    Complex.real_smul,Complex.real_smul,factor]
  push_cast
  ring

theorem frame_tangent (s : ScalarInputs u g) (x : Faces) (v : ℂ) :
    fderiv ℝ (place x.1) x.2.val (factor x.2.val • v) =
    _root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ 0 *
      ((1/2:ℝ) : ℂ) * direct (item x.1).sign v := by
  let q := (s.analysis.realized u).tiling.chambers.layout.frame x
  let c := Hurwitz.centered x.2.val
  let l := (direct (item x.1).sign).toContinuousLinearEquiv.toContinuousLinearMap
  have z : c.atZ 0 = x.2.val := c.zero.trans (if_pos x.2.property.1)
  have near : q.atZ ∘ l =ᶠ[𝓝 (0:ℂ)] place x.1 ∘ c.atZ := by
    filter_upwards [continuousAt_id.norm.eventually
      (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))] with w hw
    exact frame_site_at s x hw
  have l0 : ‖l 0‖ < 1 := by simp
  have m := DFunLike.congr_fun (near.fderiv_eq (𝕜:=ℝ)) ((1/2:ℝ) • v)
  rw [fderiv_comp _ ((q.jac l0).differentiableAt.restrictScalars ℝ) l.differentiableAt,
    fderiv_comp _ (place_diff _ (c.maps (by simp : ‖(0:ℂ)‖ < 1))) ((c.jac (by simp : ‖(0:ℂ)‖ < 1)).differentiableAt.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    l.hasFDerivAt.fderiv,tangent q l0,map_zero,map_smul,Complex.real_smul,z,
    chamber_scale _ x.2.property.1] at m
  change _ = _root_.deriv q.atZ 0 * _ * l v
  rw [←m]
  ring

#print axioms frame_at
#print axioms frame_tangent
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
