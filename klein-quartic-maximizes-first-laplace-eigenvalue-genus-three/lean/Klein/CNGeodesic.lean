import CNNormal
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # The explicit signed-distance functions along a hyperbolic geodesic

For a geodesic of speed c and a fixed lifted axis, the hyperboloid
height is sinh(d) cosh(ct) + cosh(d) h sinh(ct)/c. Here d is the
initial signed distance and h the normal component of velocity.
The removable zero-speed singularity is filled before differentiating. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi.Geodesic
def travel (c t : ℝ) := if c = 0 then t else sinh (c*t) / c

theorem travel_deriv (c t : ℝ) : HasDerivAt (travel c) (cosh (c*t)) t := by
  unfold travel
  by_cases h : c = 0
  · subst c
    simpa using hasDerivAt_id' t
  simp only [h,if_false]
  convert ((((hasDerivAt_id' t).const_mul c).sinh).div_const c) using 1
  field_simp

def height (c d h t : ℝ) := sinh d * cosh (c*t) + cosh d * h * travel c t
def vertical (c d h t : ℝ) := sinh d * (sinh (c*t) * c) + cosh d * h * cosh (c*t)
def distance (c d h t : ℝ) := arsinh (height c d h t)
def velocity (c d h t : ℝ) := (√(1 + height c d h t ^ 2))⁻¹ * vertical c d h t

theorem height_deriv (c d h t : ℝ) : HasDerivAt (height c d h) (vertical c d h t) t := by
  simpa only [height,vertical,mul_one] using
    ((((hasDerivAt_id' t).const_mul c).cosh).const_mul (sinh d)).add
      ((travel_deriv c t).const_mul (cosh d*h))

theorem derivative (c d h t : ℝ) : HasDerivAt (distance c d h) (velocity c d h t) t :=
  (height_deriv c d h t).arsinh

theorem regular (c d h : ℝ) : Continuous (velocity c d h) := by
  have z : Continuous (height c d h) :=
    continuous_iff_continuousAt.mpr fun t => (height_deriv c d h t).continuousAt
  apply Continuous.mul
  · exact (continuous_const.add (z.pow 2)).sqrt.inv₀ fun t => by positivity
  unfold vertical
  fun_prop

theorem initial (c d h : ℝ) : distance c d h 0 = d := by
  simp [distance,height,travel]

theorem first (c d h : ℝ) : velocity c d h 0 = h := by
  have k : 1 + sinh d ^ 2 = cosh d ^ 2 := by linarith only [cosh_sq_sub_sinh_sq d]
  simp only [velocity,height,travel,mul_zero,cosh_zero,sinh_zero,zero_div,ite_self,
    mul_one,zero_mul,add_zero,vertical,zero_add,k,sqrt_sq (cosh_pos d).le]
  field_simp

end Fermi.Geodesic
end
end Klein.Sys
