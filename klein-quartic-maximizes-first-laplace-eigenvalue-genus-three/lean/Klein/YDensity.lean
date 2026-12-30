import YStrip

/-! # Norm of the pulled-back quadratic differential on the signed collar

The disk coefficient is scaled by the squared boundary factor. Under
the conformal strip coordinate this becomes the coefficient of the
quadratic differential divided by the squared hyperbolic density.
The change from strip height to signed distance gives density cosh r. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory StripField Real
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000
open private Signed.strict_height from KleinSignedJac

theorem norm_transfer (u : UpperUniformization) (P : ℂ → ℂ) (b : Faces → ℂ)
    (h : ∀ p, ‖b (shearChart u p)‖ = (1-‖tube.F p‖^2)^2 * ‖P (tube.F p)‖) :
    ∀ᵐ x ∂fullRectangle (mark 18), ‖b (annChart u x)‖ =
      ‖-4 * Complex.I * _root_.deriv cover (flat x.1 x.2)^2 *
        P (cover (flat x.1 x.2))‖ / Real.cosh x.2 ^ 2 := by
  rw [fullRectangle,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ann_meas] with x hx
  let p := flatChange x
  have a : |p.2| < 1 := Signed.strict_height (abs_le.mpr (Set.Ioc_subset_Icc_self hx.2))
  have c : cos p.2 = 1 / cosh x.2 := by
    change cos (arctan (sinh x.2)) = _
    rw [cos_arctan,show 1 + sinh x.2 ^ 2 = cosh x.2 ^ 2 by linarith only [sinh_sq x.2],
      sqrt_sq (cosh_pos _).le]
  have t : tube.F p = cover (flatPoint p) := (cover_local p a).self_of_nhds
  change ‖b (shearChart u p)‖ =
    ‖-4 * Complex.I * _root_.deriv cover (flatPoint p)^2 *
      P (cover (flatPoint p))‖ / cosh x.2 ^ 2
  rw [h,← t,norm_mul,norm_mul,norm_mul,norm_neg,show ‖(4:ℂ)‖ = 4 by norm_num,
    Complex.norm_I,norm_pow,cover_scale p a,c,one_div,inv_inv,factor]
  apply (eq_div_iff (pow_ne_zero 2 (cosh_pos _).ne')).mpr
  ring

#print axioms norm_transfer
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
