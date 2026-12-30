import NRCubic

namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

variable {z : ℂ}
theorem two (h : z^2 - 2 * conj z = 3) (n : z ≠ 3) : z = -1 := by
  have v := congrArg (fun x : ℂ => conj x) h
  simp only [map_sub,map_pow,map_mul,map_ofNat,starRingEnd_self_apply] at v
  have p : (z-3)*(z+1)^3 = 0 := by
    linear_combination (z^2-3+2*conj z)*h+4*v
  exact eq_neg_of_add_eq_zero_left (pow_eq_zero ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr n)))

theorem four (h : z^2 - 2 * conj z = -1)
    (c : z^3 - 3*z*conj z+3 = z) : z = 1 := by
  have v := congrArg (fun x : ℂ => conj x) h
  simp only [map_sub,map_pow,map_mul,map_neg,map_one,map_ofNat,starRingEnd_self_apply] at v
  have p : z^4 + 2*z^2-8*z+5 = 0 := by linear_combination (z^2+1+2*conj z)*h+4*v
  have q : z^3+5*z-6 = 0 := by linear_combination 3*z*h-2*c
  linear_combination ((-3*z^2+2*z+9)/64)*q + ((3*z-2)/64)*p

theorem three (h : z^2 - 2 * conj z = z) (n : z ≠ 3)
    (c : z^3 - 3*z*conj z+3 = 3) : z = 0 := by
  have p : z^2*(z-3) = 0 := by linear_combination 3*z*h-2*c
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr n))

theorem seven (h : z^2 - 2 * conj z = z) (n : z ≠ 3)
    (c : z^3 - 3*z*conj z+3 ≠ 3) : z^2 - conj z = -1 := by
  have v := congrArg (fun x : ℂ => conj x) h
  simp only [map_sub,map_pow,map_mul,map_ofNat,starRingEnd_self_apply] at v
  have p : z*(z-3)*(z^2+z+2) = 0 := by
    linear_combination (z^2-z+2*conj z-2)*h+4*v
  have nn : z ≠ 0 := fun e => c (by simp [e])
  have q := (mul_eq_zero.mp p).resolve_left (mul_ne_zero nn (sub_ne_zero.mpr n))
  linear_combination h/2+q/2

#print axioms seven

end
end Klein.Stability.Symmetry.Canonical

