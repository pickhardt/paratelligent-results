import TwentyShrink
import MirrorMathGeometry
import SeventeenShift

/-! # The common lens of two full cutoff disks

Move the midpoint of the two centers to zero. The circular side
of the sector becomes the imaginary axis. -/
namespace Bolza.Quasi.Mirrors.Broad
open Metric Mirror
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

private theorem midpoint :
    2 * (Mirror.p:ℂ) = (Triangle.a:ℂ)*(1+(Mirror.p:ℂ)^2) := by
  have q : Mirror.p = Triangle.P := by
    unfold Mirror.p Triangle.P Triangle.a Triangle.b
    rw [show 1-(Real.sqrt 2-1) = 2-Real.sqrt 2 by ring]
  rw [q]
  exact_mod_cast Triangle.circle

private theorem reflect_aux (P A Z : ℂ) (h : 2*P = A*(1+P^2))
    (h₀ : 1+P*Z ≠ 0) (h₁ : 1+P*(-Z) ≠ 0)
    (h₂ : 1-A*((P+Z)/(1+P*Z)) ≠ 0) :
    (A-((P+Z)/(1+P*Z)))/(1-A*((P+Z)/(1+P*Z))) =
      (P+(-Z))/(1+P*(-Z)) := by
  rw [div_eq_div_iff h₂ h₁]
  field_simp
  linear_combination (Z^2-1)*h

theorem reflect {w : ℂ} (hw : ‖w‖ < 1) :
    circle (mobius w) = mobius (-star w) := by
  have a : ‖mobius w‖ < 1 :=
    (sq_lt_one_iff₀ (norm_nonneg _)).mp
      (sub_pos.mp ((mobius_metric hw).2 ▸
        mul_pos (mobius_metric hw).1 (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide)))))
  have b := circle_den a
  have c : star (mobius w) = ((Mirror.p:ℂ)+star w)/(1+(Mirror.p:ℂ)*star w) := by
    simp [mobius,Complex.star_def]
  rw [c] at b
  rw [circle,c]
  exact reflect_aux _ _ _ midpoint (denom_ne (by simpa using hw))
    (denom_ne (by simpa using hw)) b

theorem midpoint_coord {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ mobius w = z ∧ mobius (-star w) = circle z := by
  have pp : (-(Mirror.p:ℂ)) ∈ ball (0:ℂ) 1 := by
    have h : 0.36455 ≤ Mirror.p ∧ Mirror.p ≤ 0.36458 := Radial.Mirror.parameter_bounds
    rw [mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  obtain ⟨w,b,e⟩ := (Tube.shift_bij pp (norm_one (α:=ℂ))).surjOn
    (show z ∈ ball (0:ℂ) 1 by rwa [mem_ball,dist_zero_right])
  rw [mem_ball,dist_zero_right] at b
  have eq : mobius w = z := by
    simpa only [Tube.shift,star_neg,show star (Mirror.p:ℂ) = Mirror.p from Complex.conj_ofReal _,
      neg_mul,sub_neg_eq_add,one_mul,add_comm w,mobius] using e
  exact ⟨w,b,eq,by rw [← eq,reflect b]⟩

#print axioms reflect
#print axioms midpoint_coord
end
end Bolza.Quasi.Mirrors.Broad
