import TwentyDiskRel
import TwentyTransport

/-! # The action of each disk generator after recentering

In coordinates centered at a point and its image the straight-side
reflection is conjugation, and the rotation angle stays fixed. For
the circular reflection the remaining unit factor is the negative
ratio of a denominator and its conjugate. -/
namespace Bolza.Quasi.Mirrors
open Triangle (a)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def CompatibleDisk (T : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w : ℂ, ‖w‖ < 1 →
    (T w - T z)/(1-star (T z)*T w) = A ((w-z)/(1-star z*w))

theorem compatible_star : CompatibleDisk star := by
  intro z _
  refine ⟨Complex.conjLIE,?_⟩
  intro w _
  change _ = star _
  rw [star_div₀,star_sub,star_sub,star_one,star_mul,mul_comm (star w)]

theorem compatible_spin : CompatibleDisk spin := by
  let u : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)
  have n : ‖u‖ = 1 := by simpa [u,spin] using norm_spin 1
  have i : star u * u = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,n]
    norm_num
  intro z _
  refine ⟨rotate u n,?_⟩
  intro w _
  change (u*w-u*z)/(1-star (u*z)*(u*w)) = u*((w-z)/(1-star z*w))
  rw [star_mul,mul_assoc (star z),← mul_assoc (star u),i,one_mul,← mul_sub,mul_div_assoc]

private theorem denominator {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1-star z*w ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have k : ‖star z*w‖ < 1 := by
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg w) hz.le).trans_lt hw
  rw [← e,norm_one] at k
  exact lt_irrefl _ k

private theorem fraction {A u v z : ℂ}
    (du : 1-A*u ≠ 0) (dv : 1-A*v ≠ 0) (dz : 1-A*z ≠ 0)
    (dw : 1-z*u ≠ 0) (df : 1-((A-z)/(1-A*z))*((A-u)/(1-A*u)) ≠ 0) :
    ((A-u)/(1-A*u)-(A-v)/(1-A*v))/(1-((A-z)/(1-A*z))*((A-u)/(1-A*u))) =
      (-(1-A*z)/(1-A*v))*((u-v)/(1-z*u)) := by
  rw [div_eq_iff df]
  field_simp
  ring

theorem compatible_circle : CompatibleDisk circle := by
  intro z hz
  have d := circle_den hz
  have dz := circle_den (z:=star z) (by rw [norm_star]; exact hz)
  rw [star_star] at dz
  let u := -(1-(a:ℂ)*z)/(1-(a:ℂ)*star z)
  have n : ‖u‖ = 1 := by
    have e : star (1-(a:ℂ)*star z) = 1-(a:ℂ)*z := by
      rw [star_sub,star_one,star_mul,star_star,show star (a : ℂ) = a from Complex.conj_ofReal _,
        mul_comm]
    unfold u
    rw [norm_div,norm_neg,← e,norm_star,div_self (norm_ne_zero_iff.mpr d)]
  refine ⟨Complex.conjLIE.trans (rotate u n),?_⟩
  intro w hw
  have k := denominator (circle_inside hz) (circle_inside hw)
  have e : star (circle z) = ((a:ℂ)-z)/(1-(a:ℂ)*z) := by
    rw [circle_star hz,circle,star_star]
  rw [e] at k
  change _ = u * star ((w-z)/(1-star z*w))
  rw [e,star_div₀,star_sub,star_sub,star_one,star_mul,star_star,mul_comm (star w) z]
  have j := denominator (z:=star z) (w:=star w) (by rwa [norm_star]) (by rwa [norm_star])
  rw [star_star] at j
  exact fraction (circle_den hw) d dz j k

#print axioms compatible_star
#print axioms compatible_spin
#print axioms compatible_circle
end
end Bolza.Quasi.Mirrors
