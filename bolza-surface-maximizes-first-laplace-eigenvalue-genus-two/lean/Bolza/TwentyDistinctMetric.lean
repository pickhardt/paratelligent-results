import TwentyAntipodes

/-! # The systolic obstruction to identifying opposite centers -/
namespace Bolza.PeriodDisk
open Metric
set_option maxHeartbeats 1800000

theorem BolzaSystole.separate {X : Type} {p : X → ℂ → X} (sys : BolzaSystole p)
    (x : X) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (ne : z ≠ w) (small : coshDist z w ≤ 10.5) : p x z ≠ p x w := by
  intro e
  have bd : BddBelow (displacements p) := by
    refine ⟨1,?_⟩
    rintro _ ⟨_,u,v,hu,hv,_,_,rfl⟩
    have pos (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) : 0 < 1-‖t‖^2 := by
      rw [mem_ball,dist_zero_right] at ht
      exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ht (by decide))
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (mul_pos (pos u hu) (pos v hv)).le)
  obtain ⟨ℓ,hl,hd⟩ := sys
  have a : coshDist z w ∈ displacements p :=
    ⟨x,z,w,by rwa [mem_ball,dist_zero_right],by rwa [mem_ball,dist_zero_right],ne,e,rfl⟩
  have q := (csInf_le bd a).trans small
  rw [hd,show ℓ = 2*(ℓ/2) by ring,Real.cosh_two_mul,Real.sinh_sq,hl] at q
  have r : 1.4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith only [q,r]

end Bolza.PeriodDisk

namespace Bolza.Quasi.Mirrors
open Triangle (a b b_bounds)
open PeriodDisk
set_option maxHeartbeats 1800000

theorem opposite_separate {X : Type} {p : X → ℂ → X}
    (sys : BolzaSystole p) (o : X) :
    p o a ≠ p o (spin (spin a)) := by
  have ha : ‖(a:ℂ)‖ < 1 := by
    rw [← circle_zero]
    exact circle_inside (by norm_num)
  have sq : a^2 = b := Real.sq_sqrt b_bounds.1.le
  have ns : ‖(a:ℂ)‖^2 = b := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
  have ds : ‖(a:ℂ) - spin (spin a)‖^2 = 2*b := by
    rw [spin_twice,Complex.sq_norm,Complex.normSq_apply]
    simp
    linarith only [sq]
  apply sys.separate o ha (spin_inside (spin_inside ha))
  · intro eq
    rw [sub_eq_zero.mpr eq,norm_zero] at ds
    linarith only [ds,b_bounds.1]
  · rw [coshDist,ds,norm_spin,norm_spin,ns]
    have v : 5/9 ≤ 1-b := by linarith only [b_bounds.2]
    have w : 0 < 1-b := by linarith only [v]
    rw [← le_sub_iff_add_le',div_le_iff₀ (mul_pos w w)]
    linarith only [b_bounds.2,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 5/9) v]

#print axioms opposite_separate
end Bolza.Quasi.Mirrors
