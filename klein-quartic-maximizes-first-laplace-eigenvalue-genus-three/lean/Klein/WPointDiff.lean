import WGauss

/-! Regularity of the vector fields used in the three applications
of the divergence theorem. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Finset Real
open scoped RealInnerProductSpace ENat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {f u : ℂ → ℝ}

theorem line_smooth (hf : ContDiff ℝ 2 f) (j : Bool) : ContDiff ℝ 1 (rpartialLine j f) := by
  have e : rpartialLine j f = fun z => fderiv ℝ f z (Jet.direction j) := by
    funext z
    exact ((hf.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (Jet.affine z (Jet.direction j)) (by simp)).deriv
  rw [e]
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact h.clm_apply contDiff_const

private theorem re_smooth : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
private theorem im_smooth : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff

private theorem den_smooth : ContDiff ℝ 1 Radial.den :=
  contDiff_const.sub ((re_smooth.pow 2).add (im_smooth.pow 2))

private theorem top_smooth : ContDiff ℝ 1 Radial.top :=
  contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul re_smooth)).sub
    (contDiff_const.mul im_smooth))

theorem factor_smooth : ContDiff ℝ 1 factor := by
  have t : factor = fun z : ℂ => (1-(z.re^2+z.im^2))/2 := by
    funext z
    rw [factor,Radial.norm_identity]
  rw [t]
  exact den_smooth.div_const 2

theorem grad_smooth (hf : ContDiff ℝ 2 f) (j : Bool) :
    ContDiff ℝ 1 (fun z => rgradient f z j) :=
  factor_smooth.mul (line_smooth hf j)

theorem vsq_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (vSq f) :=
  ((grad_smooth hf false).pow 2).add ((grad_smooth hf true).pow 2)

theorem force_smooth (j : Bool) (z : ℂ) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 1 (Radial.field j) z := by
  have a : ContDiffAt ℝ 1 Radial.potential z := by
    have n := (Radial.den_pos hz).ne'
    have t : ContDiffAt ℝ 1 Radial.top z := top_smooth.contDiffAt
    have d : ContDiffAt ℝ 1 Radial.den z := den_smooth.contDiffAt
    exact (t.div d n).sub contDiffAt_const
  have m : ContDiffAt ℝ 1 (Radial.coord j) z := by
    cases j
    · exact re_smooth.contDiffAt
    · exact im_smooth.contDiffAt
  exact (m.mul (a.add contDiffAt_const)).sub contDiffAt_const

theorem green_diff (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (j : Bool) (z : ℂ) (_hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (greenField f u j) z :=
  ((hu.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).mul (grad_smooth hf j)).contDiffAt

theorem field_diff (hf : ContDiff ℝ 2 f) (j : Bool) (z : ℂ) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 1 (radialField (fun x => (f x)^2) j) z :=
  (force_smooth j z hz).mul (((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).pow 2).contDiffAt)

theorem grad_diff (hf : ContDiff ℝ 2 f) (j : Bool) (z : ℂ) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 1 (radialField (vSq f) j) z :=
  (force_smooth j z hz).mul (vsq_smooth hf).contDiffAt

#print axioms green_diff
#print axioms field_diff
#print axioms grad_diff
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
