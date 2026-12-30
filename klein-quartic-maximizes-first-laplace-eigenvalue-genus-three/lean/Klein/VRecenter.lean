import VModeChart
import VFace

/-! The half-speed axes at the disk origin become the orthonormal
coordinate directions at any chamber point after recentering. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open Hurwitz DeckFrame ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

private theorem ray_derivative (b : Bool) :
    HasDerivAt (Layout.axisRay b) (Jet.direction b / 2) 0 := by
  cases b
  · exact complex_path.div_const 2
  · simpa only [Layout.axisRay,Jet.direction,if_true,mul_one] using
      (complex_path.const_mul Complex.I).div_const 2

theorem recentered (f : ℂ → Vec) {z : ℂ} (h : z ∈ Hurwitz.sector)
    (d : DifferentiableAt ℝ f z) (b : Bool) :
    HasDerivAt (fun t : ℝ => f ((Hurwitz.centered z).atZ (Layout.axisRay b t)))
      ((factor z : ℂ) • partialLine b f z) 0 := by
  have line : partialLine b f z = fderiv ℝ f z (Jet.direction b) :=
    (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z (Jet.direction b)) (by simp)).deriv
  have o : (Hurwitz.centered z).origin = z := if_pos h.1
  have m := ((Hurwitz.centered z).center_deriv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 (ray_derivative b) (Layout.axisRay_zero b).symm
  have j := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 m (by simp [Layout.axisRay_zero,Motion.zero,o])
  rw [line,Complex.coe_smul,← map_smul]
  convert j using 2
  change factor z • Jet.direction b =
    Jet.direction b / 2 * ((Hurwitz.centered z).phase * (1 - (‖(Hurwitz.centered z).origin‖^2:ℝ)))
  rw [centered_phase,o,Complex.real_smul,factor]
  push_cast
  ring

theorem place_diff (i : Symmetry.G) {z : ℂ} (h : ‖z‖ < 1) :
    DifferentiableAt ℝ (DeckFrame.place i) z := by
  have a : DifferentiableAt ℝ (direct (item i).sign) (Hurwitz.shift.atZ z) :=
    (direct (item i).sign).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
  have d := (Hurwitz.shift.jac h).differentiableAt.restrictScalars ℝ
  have y : ‖direct (item i).sign (Hurwitz.shift.atZ z)‖ < 1 := by
    rw [direct_norm]
    exact Hurwitz.shift.maps h
  exact ((((lifts i).jac y).differentiableAt.restrictScalars ℝ).comp _ a).comp z d

#print axioms recentered
#print axioms place_diff
end
end Klein.Stability.Tiles.Triangulation.Standard
