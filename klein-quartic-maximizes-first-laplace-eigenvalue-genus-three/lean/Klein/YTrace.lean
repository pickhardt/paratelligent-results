import YTest

/-! # The scalar Laplacian in a centered disk
Recentring by the disk motion contributes no drift to the trace, by
the Cauchy–Riemann equations. Its linear part rescales the two axes
by twice the conformal factor used by the chamber Laplacian. -/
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

open private d2 from XChain
open private tangent from XMotion
open private directional from XEquation
open private mobius_smooth from WCapped

private theorem motion_trace (q : Motion) :
    secondAt q.atZ 0 1 1 + secondAt q.atZ 0 Complex.I Complex.I = 0 := by
  have d := mobius_smooth q (z:=0) (by simp)
  have k (v : ℂ) : secondAt q.atZ 0 v Complex.I = Complex.I * secondAt q.atZ 0 v 1 := by
    let L := ContinuousLinearMap.mul ℝ ℂ Complex.I
    have a := (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).hasFDerivAt.comp 0 (d2 d).hasFDerivAt
    have e : (fun z => fderiv ℝ q.atZ z Complex.I) =ᶠ[𝓝 0]
        L ∘ (fun z => fderiv ℝ q.atZ z 1) := by
      filter_upwards [continuousAt_id.norm.eventually
        (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))] with w hw
      change fderiv ℝ q.atZ w Complex.I = Complex.I * fderiv ℝ q.atZ w 1
      change ‖w‖ < 1 at hw
      rw [tangent q hw,tangent q hw,one_mul]
    rw [← second_axis d,e.fderiv_eq]
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (L.hasFDerivAt.comp 0 a).fderiv
  rw [k Complex.I,second_symm d Complex.I 1,k 1,←mul_assoc]
  simp

private theorem motion_scale {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    fderiv ℝ (Hurwitz.centered z).atZ 0 v = (2 * factor z) • v := by
  rw [tangent _ (by simp), (Hurwitz.centered z).center_deriv.deriv, centered_phase,
    show (Hurwitz.centered z).origin = z from if_pos hz,
    Complex.real_smul,factor]
  push_cast
  ring

theorem trace_recenter {F : ℂ → ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (d : ContDiffAt ℝ 2 F z) :
    let f := F ∘ (Hurwitz.centered z).atZ
    secondAt f 0 1 1 / 4 + secondAt f 0 Complex.I Complex.I / 4 = -lapAt F z := by
  let q := Hurwitz.centered z
  have o : q.atZ 0 = z := q.zero.trans (if_pos hz)
  have c := mobius_smooth q (z:=0) (by simp)
  have h : ContDiffAt ℝ 2 F (q.atZ 0) := by rw [o]; exact d
  have t := motion_trace q
  change secondAt (F ∘ q.atZ) 0 1 1 / 4 +
    secondAt (F ∘ q.atZ) 0 Complex.I Complex.I / 4 = _
  rw [second_comp h c,second_comp h c,o,eq_neg_of_add_eq_zero_left t,map_neg,
    lapAt,directional d false,directional d true]
  unfold q
  rw [motion_scale hz,motion_scale hz]
  simp only [secondAt,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,Jet.direction,Bool.false_eq_true,if_false,if_true]
  ring

theorem center_trace (s : ScalarInputs u g) (n : ℕ) (x : Faces) :
    let f := diskRead u (s.spectrum.f n) ∘ centerChart s x
    secondAt f 0 1 1 / 4 + secondAt f 0 Complex.I Complex.I / 4 =
      -s.spectrum.scalar.eigen n * diskRead u (s.spectrum.f n) (place x.1 x.2.val) := by
  let v := diskRead u (s.spectrum.f n)
  let F := v ∘ place x.1
  have near : v ∘ centerChart s x =ᶠ[𝓝 0] F ∘ (Hurwitz.centered x.2.val).atZ := by
    filter_upwards [continuousAt_id.norm.eventually
      (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))] with w hw
    exact congrArg v (frame_site_at s x hw)
  have d : ContDiffAt ℝ 2 F x.2.val := by
    have h := place_in x.1 x.2.property.1
    exact ((s.spectrum.smooth n).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr h))).comp _ (place_smooth _ x.2.property.1)
  dsimp only
  rw [second_congr near,second_congr near,trace_recenter x.2.property.1 d,
    s.spectrum.equation n x.1 _ x.2.property,neg_mul]

#print axioms center_trace
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
