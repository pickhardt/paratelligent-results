import MSelected

/-! # The marked period density is independent of the angular normalization

The choice of a local parameter depends on the center alone. Its
derivative at the center acquires precisely the unit factor used to
rotate that disk. Thus the period construction uses the density of
the original family, even at the branch points and at infinity.
-/
namespace Bolza.Geo
open PeriodSym.Curve Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 24000

namespace SharedDisk

private theorem rotate_deriv (f : ℂ → ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    deriv (fun z => f (a * z)) 0 = deriv f 0 * a := by
  by_cases h : DifferentiableAt ℂ f 0
  · have u : HasDerivAt (fun z => a * z) a 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul a
    have v : HasDerivAt f (deriv f 0) (a * 0) := by
      rw [mul_zero]
      exact h.hasDerivAt
    exact (v.comp (0 : ℂ) u).deriv
  · have n : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; exact one_pos)
    have j : ¬ DifferentiableAt ℂ (fun z => f (a * z)) 0 := by
      intro d
      have e : DifferentiableAt ℂ (fun z => f (a * z)) (a⁻¹ * 0) := by
        rw [mul_zero]
        exact d
      have b : DifferentiableAt ℂ (fun z => a⁻¹ * z) 0 :=
        (differentiableAt_const _).mul differentiableAt_id
      apply h
      simpa only [Function.comp_def,mul_inv_cancel_left₀ n] using e.comp (0:ℂ) b
    rw [deriv_zero_of_not_differentiableAt j,deriv_zero_of_not_differentiableAt h,zero_mul]

theorem rotate_speed (p : ℂ → Point) {a : ℂ} (ha : ‖a‖ = 1) :
    speed (fun z => p (a * z)) 0 = speed p 0 * a := by
  rw [speed,speed,mul_zero]
  exact rotate_deriv (localParam (p 0) ∘ p) ha

end SharedDisk

theorem CentralBasis.density {D : ChosenDisks} (s : CentralBasis D) :
    centralDensity (borelDisks s.family) = centralDensity D := by
  obtain ⟨a,u,rot⟩ := s.base_rotation
  funext x
  let y := (SharedDisk.pointEquiv chosen_base).symm x
  have e : sharedCover (borelDisks s.family) x =
      fun z => sharedCover D x (a y * z) := by
    funext z
    change SharedDisk.pointEquiv chosen_base
      ((borelDisks s.family Quintic.base.moduli).cover y z) = _
    rw [rot]
    rfl
  rw [centralDensity,centralDensity,e,SharedDisk.rotate_speed _ (u y),norm_mul,u,mul_one]

#print axioms SharedDisk.rotate_speed
#print axioms CentralBasis.density
end
end Bolza.Geo
