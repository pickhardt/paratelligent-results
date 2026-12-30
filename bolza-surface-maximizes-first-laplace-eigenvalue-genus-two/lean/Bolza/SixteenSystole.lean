import SixteenEnergy
import SixteenMode

/-! # A lower bound for the core length of an immersed cylinder

For the shifted mode the mean M equals a times the area of the
cylinder, in units of surface area. Comparing the two energy bounds
gives a M ≤ M². Since M is positive the cylinder covers at least one
surface area with multiplicity. This argument includes equality of the
two spectral gaps and does not divide by a variance.
-/
namespace Bolza.Tube
open MeasureTheory Real
noncomputable section
set_option maxHeartbeats 2000000

theorem compare_mass {d ξ a M B E : ℝ} (hξ : 0 < ξ) (gap : ξ ≤ d)
    (hp : 0 < M) (hn : 0 ≤ E) (lower : d * (B-M^2) ≤ E)
    (upper : E ≤ ξ * (B-a*M)) : a ≤ M := by
  have h : 0 ≤ B-a*M := nonneg_of_mul_nonneg_right (hn.trans upper) hξ
  have k := lower.trans (upper.trans (mul_le_mul_of_nonneg_right gap h))
  have b := le_of_mul_le_mul_left k (hξ.trans_le gap)
  apply le_of_mul_le_mul_right _ hp
  linarith only [b]

namespace Cylinder
variable {X : Type} [MeasurableSpace X] {ν : Measure X} {d ℓ ξ : ℝ}
  (c : Cylinder ν d ℓ)
include c

theorem volume (e : Eigenmode ξ) (gap : ξ ≤ d) : 2 * π ≤ ℓ * sinh R := by
  have m := (c.mass e).2
  have ha := e.a_pos
  have p : 0 < 2 * π := by positivity
  have hp : 0 < ∫ y, c.F e y ∂ν := by
    rw [m]
    exact div_pos (mul_pos (mul_pos c.pos ha)
      (sinh_pos_iff.mpr (by norm_num [R]))) p
  have b := compare_mass e.pos gap hp (integral_nonneg fun _ => sq_nonneg _)
    (c.poincare _ _ (c.regular e)) (c.energy_le e)
  rw [m, le_div_iff₀ p] at b
  apply le_of_mul_le_mul_left _ ha
  linarith only [b]

/-- A core length bound. For the cylinder of a shortest geodesic this
is the systole estimate. -/
theorem systole (high : 3.838878 ≤ d) : 2.745426 < ℓ := by
  obtain ⟨_,⟨e⟩⟩ := mode_exists
  exact numerical_systole c.pos (c.volume e (e.bound.le.trans high))

#print axioms volume
#print axioms systole
end Cylinder
end
end Bolza.Tube
