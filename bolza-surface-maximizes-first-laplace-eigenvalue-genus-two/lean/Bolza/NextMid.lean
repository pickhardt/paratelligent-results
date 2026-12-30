import TwentyLiftRel
import MirrorMathGeometry

/-! # Centering the circular mirror

The translation taking the midpoint P to zero straightens the
circular side into the imaginary axis. In coordinates recentered at
any point of the disk the same translation acts by a unit scalar. -/

namespace Bolza.Quasi.Mirrors
open Metric
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12500

def mid (z : ℂ) := (z-(Mirror.p:ℂ))/(1-(Mirror.p:ℂ)*z)

theorem mirror_parameter : Mirror.p = Triangle.P := by
  unfold Mirror.p Triangle.P Triangle.a Triangle.b
  rw [show 1-(Real.sqrt 2-1) = 2-Real.sqrt 2 by ring]

private theorem p_ball : (Mirror.p:ℂ) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,mirror_parameter,
    abs_of_pos Triangle.p_bounds.1]
  exact Triangle.valid.p1

private theorem mid_den {z : ℂ} (hz : ‖z‖ < 1) : 1 - (Mirror.p:ℂ)*z ≠ 0 := by
  simpa only [Mirror.real_star] using Tube.shift_denom p_ball
    (show z ∈ ball (0:ℂ) 1 by rwa [mem_ball,dist_zero_right])

theorem mid_inside {z : ℂ} (hz : ‖z‖ < 1) : ‖mid z‖ < 1 := by
  simpa only [Tube.shift,Mirror.real_star,one_mul,mem_ball,dist_zero_right,mid] using
    Tube.shift_ball p_ball (norm_one (α := ℂ))
      (show z ∈ ball (0:ℂ) 1 by rwa [mem_ball,dist_zero_right])

theorem mobius_mid {z : ℂ} (hz : ‖z‖ < 1) : Mirror.mobius (mid z) = z := by
  have d := mid_den hz
  rw [Mirror.mobius,div_eq_iff (Mirror.denom_ne (mid_inside hz)),mid]
  field_simp
  ring

private theorem cross_fraction {u a v : ℂ}
    (e : 2*u = a*(1+u^2)) (d : 1-u*v ≠ 0)
    (g : 1+u*(-((v-u)/(1-u*v))) ≠ 0) (f : 1-a*v ≠ 0) :
    (u + -((v-u)/(1-u*v)))/(1+u*(-((v-u)/(1-u*v)))) = (a-v)/(1-a*v) := by
  rw [div_eq_div_iff g f]
  field_simp
  linear_combination (1-v^2)*e

theorem mobius_cross {z : ℂ} (hz : ‖z‖ < 1) :
    Mirror.mobius (-star (mid z)) = circle z := by
  have g := Mirror.denom_ne (w:=-star (mid z)) (by rw [norm_neg,norm_star]; exact mid_inside hz)
  have e : 2*(Mirror.p:ℂ) = (Triangle.a:ℂ)*(1+(Mirror.p:ℂ)^2) := by
    rw [mirror_parameter]
    exact_mod_cast Triangle.circle
  rw [Mirror.mobius,circle]
  simp only [mid,star_div₀,star_sub,star_mul',Mirror.real_star,star_one] at g ⊢
  exact cross_fraction e (mid_den (star_inside hz)) g (circle_den hz)

private theorem shift_fraction {u t z w : ℂ}
    (dt : 1-u*t ≠ 0) (dz : 1-u*z ≠ 0) (dw : 1-u*w ≠ 0)
    (de : 1-t*w ≠ 0) (df : 1-((t-u)/(1-u*t))*((w-u)/(1-u*w)) ≠ 0) :
    ((w-u)/(1-u*w)-(z-u)/(1-u*z))/(1-((t-u)/(1-u*t))*((w-u)/(1-u*w))) =
      ((1-u*t)/(1-u*z))*((w-z)/(1-t*w)) := by
  rw [div_eq_iff df]
  field_simp
  ring

theorem mid_shift {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ w : ℂ, ‖w‖ < 1 →
      (mid w - mid z)/(1-star (mid z)*mid w) = r*((w-z)/(1-star z*w)) := by
  refine ⟨(1-(Mirror.p:ℂ)*star z)/(1-(Mirror.p:ℂ)*z),?_,?_⟩
  · have e : star (1-(Mirror.p:ℂ)*z) = 1-(Mirror.p:ℂ)*star z := by
      rw [star_sub,star_one,star_mul',Mirror.real_star]
    rw [norm_div,← e,norm_star,div_self (norm_ne_zero_iff.mpr (mid_den hz))]
  intro w hw
  have disk {v : ℂ} (h : ‖v‖ < 1) : v ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  have d := Tube.shift_denom (disk (mid_inside hz)) (disk (mid_inside hw))
  simp only [mid,star_div₀,star_sub,star_mul',Mirror.real_star,star_one] at d ⊢
  exact shift_fraction (mid_den (star_inside hz)) (mid_den hz) (mid_den hw)
    (Tube.shift_denom (disk hz) (disk hw)) d

#print axioms mid_inside
#print axioms mobius_mid
#print axioms mobius_cross
#print axioms mid_shift
end
end Bolza.Quasi.Mirrors
