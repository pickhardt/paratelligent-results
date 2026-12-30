import NTReflect
import UWall
import WNormal

/-! # Fixed points of the chart reflections

The two rays are the real axes after rotation. On the curved side
the edge equation gives the Euclidean circle of inversion. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open Atlas Column
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 34000

private theorem fixed_ray (t : ℝ) {z : ℂ} (e : Real.cos t*z.im = Real.sin t*z.re) :
    geoPhase t ^ 2 * conj z = z := by
  have a : geoPhase t * conj z = conj (geoPhase t) * z := by
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,geoPhase,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    linarith only [e]
  have u : geoPhase t * conj (geoPhase t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_geoPhase]
    simp
  linear_combination geoPhase t * a + z * u

private theorem fixed_circle {z : ℂ}
    (e : 2*z.re = Real.sqrt (Hurwitz.t Hurwitz.eta^2-3)*(1+‖z‖^2)) :
    Glass.invCircle ht geoRad z = z := by
  have ht0 : ht ≠ 0 := by linarith only [height.1]
  have R : geoRad^2 = ht^2 - 1 := Real.sq_sqrt (by nlinarith only [height.1])
  rw [Hurwitz.radial_eq,one_div,← div_eq_inv_mul,eq_div_iff ht0,Radial.norm_identity] at e
  have q : ‖z - ht‖^2 = geoRad^2 := by
    rw [Radial.norm_identity,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
    linear_combination -e - R
  have t : (z-ht)*(conj z-ht) = (geoRad:ℂ)^2 := by
    rw [show conj z - ht = conj (z - ht) by simp,Complex.mul_conj,Complex.normSq_eq_norm_sq,q,
      Complex.ofReal_pow]
  have n : conj z - ht ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at t
    exact (pow_ne_zero 2 (show (geoRad:ℂ) ≠ 0 by
      exact_mod_cast (show geoRad ≠ 0 by linarith only [geoRadius.1]))) t.symm
  rw [Glass.invCircle,add_comm,← eq_sub_iff_add_eq,div_eq_iff n,t]

theorem fixed_glass (s : Atlas.Wall) {z : ℂ} (_h : ‖z‖ < 1) (e : Hurwitz.onEdge s z) :
    Glass.change s z = z := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by fin_cases s <;> decide) with rfl|rfl|rfl
  · rw [Glass.change,if_neg (by decide : (0:Wall) ≠ 2),identify 0 (by decide)]
    exact fixed_ray t₀ e
  · rw [Glass.change,if_neg (by decide : (1:Wall) ≠ 2),identify 1 (by decide)]
    change z.im = 0 at e
    exact fixed_ray 0 (by simp [e])
  · exact fixed_circle e

#print axioms fixed_glass
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
