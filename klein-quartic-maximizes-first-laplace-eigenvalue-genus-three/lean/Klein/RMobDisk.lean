import RMobDef

/-! A center and a phase determine a holomorphic immersion into the unit disk.
A difference of squared norms controls the image and denominator. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000


namespace Motion

variable (f : Motion)
def den (z : ℂ) := 1 + conj f.origin * (f.phase*z)

theorem phase_ne : f.phase ≠ 0 := norm_ne_zero_iff.mp (by rw [f.unit];norm_num)

theorem gap : 0 < 1 - ‖f.origin‖^2 := by
  nlinarith only [f.inside,norm_nonneg f.origin]

theorem mulbar (x : ℂ) : x * conj x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.sq_norm]

theorem unit_prod : f.phase * conj f.phase = 1 := by
  rw [mulbar,f.unit];norm_num

private theorem identity_norm (a b : ℂ) :
    ‖1+conj a*b‖^2 - ‖a+b‖^2 = (1-‖a‖^2)*(1-‖b‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,←mulbar,
    map_add,map_one,map_mul,starRingEnd_self_apply]
  ring

theorem smaller {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f.origin+f.phase*z‖ < ‖f.den z‖ := by
  have e := identity_norm f.origin (f.phase*z)
  rw [norm_mul,f.unit,one_mul] at e
  have p : 0 < 1 - ‖z‖^2 := by nlinarith only [hz,norm_nonneg z]
  unfold den
  nlinarith only [norm_nonneg (1+conj f.origin*(f.phase*z)),e,mul_pos f.gap p]

theorem den_ne {z : ℂ} (hz : ‖z‖ < 1) : f.den z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (f.smaller hz))

theorem maps {z : ℂ} (hz : ‖z‖ < 1) : ‖f.atZ z‖ < 1 := by
  rw [atZ,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (f.den_ne hz))).mpr (f.smaller hz)

theorem jac {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt f.atZ (f.phase * (1-(‖f.origin‖^2:ℝ)) / f.den z ^ 2) z := by
  have t := (hasDerivAt_id' z).const_mul f.phase
  have e := (t.const_add f.origin).div ((t.const_mul (conj f.origin)).const_add 1) (f.den_ne hz)
  rw [←mulbar]
  convert e using 1
  unfold den
  ring

theorem derivative {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt f.atZ a z := by
  refine ⟨_,div_ne_zero (mul_ne_zero f.phase_ne ?_) (pow_ne_zero _ (f.den_ne hz)),f.jac hz⟩
  exact_mod_cast f.gap.ne'

theorem center_deriv :
    HasDerivAt f.atZ (f.phase * (1-(‖f.origin‖^2:ℝ))) 0 := by
  simpa [den] using f.jac (z:=0) (by simp)

end Motion

theorem disk_inside {z r : ℂ} (hz : ‖z‖<1) (hr : ‖r‖=1) {t : ℝ} (ht : ‖(t:ℂ)‖<1) :
    ‖diskChange z r t‖<1 :=
  Motion.maps ⟨z,r,hz,hr⟩ ht

#print axioms Motion.derivative
#print axioms Motion.center_deriv
end
end Klein.Stability.Tiles.Triangulation
