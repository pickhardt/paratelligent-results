import SixteenSheets
import Mathlib.Topology.Algebra.Module.Determinant

/-! # Area scale of an orthogonal coordinate frame

The two columns of the differential have prescribed lengths and are
orthogonal. Their Gram determinant determines the absolute Jacobian
without making an orientation choice. -/
namespace Bolza.Tube
set_option maxHeartbeats 1900000

theorem det_columns (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem metric_det {L : ℂ →L[ℝ] ℂ} {K B : ℝ} (hk : 0 < K)
    (h : ∀ v : ℂ, 4 * ‖L v‖^2 = B^2 * (K^2*v.re^2 + R^2*v.im^2)) :
    |L.det| = B^2 * K * R / 4 := by
  have len (v : ℂ) : (L v).re^2 + (L v).im^2 = B^2 * (K^2*v.re^2 + R^2*v.im^2) / 4 := by
    rw [← h v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h₁ : (L 1).re^2 + (L 1).im^2 = B^2 * K^2 / 4 := by simpa using len 1
  have h₂ : (L Complex.I).re^2 + (L Complex.I).im^2 = B^2 * R^2 / 4 := by
    simpa using len Complex.I
  have orth : (L 1).re * (L Complex.I).re + (L 1).im * (L Complex.I).im = 0 := by
    have p := len (1 + Complex.I)
    rw [map_add, Complex.add_re, Complex.add_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at p
    linarith only [p, h₁, h₂]
  have hr : 0 < R := by norm_num [R]
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, det_columns]
  calc
    _ = ((L 1).re^2 + (L 1).im^2) * ((L Complex.I).re^2 + (L Complex.I).im^2) -
        ((L 1).re * (L Complex.I).re + (L 1).im * (L Complex.I).im)^2 := by ring
    _ = _ := by rw [h₁, h₂, orth]; ring

#print axioms metric_det
end Bolza.Tube
