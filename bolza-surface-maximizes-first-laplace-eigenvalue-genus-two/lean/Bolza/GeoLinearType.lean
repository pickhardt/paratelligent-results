import GeoTypes

/-! A covector complex-linear for the deformed tangent structure
annihilates the new antiholomorphic line. Testing the tangent vector
one suffices, once the complex structure is given. -/
namespace Bolza.Geo
open scoped ComplexConjugate
open Complex (I)

theorem linear_type (b f g : ℂ) (J : ℂ → ℂ)
    (hJ : ∀ v, J v + b * conj (J v) = I * (v + b * conj v))
    (h : ∀ v, f * J v + conj g * conj (J v) = I * (f * v + conj g * conj v)) :
    OfType b f g := by
  have e : (conj g - b*f) * (conj (J 1) - I * conj (1:ℂ)) = 0 := by
    linear_combination h 1 - f * hJ 1
  apply (ofType_iff b f g).mpr
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp e).resolve_right
  intro hz
  have hj : conj (J 1) = I := by simpa using sub_eq_zero.mp hz
  have u : J 1 = -I := by simpa using congrArg (starRingEnd ℂ) hj
  have v := hJ 1
  rw [u, map_neg, Complex.conj_I, neg_neg, map_one] at v
  apply Complex.I_ne_zero
  linear_combination -(1/2:ℂ) * v

#print axioms linear_type
end Bolza.Geo
