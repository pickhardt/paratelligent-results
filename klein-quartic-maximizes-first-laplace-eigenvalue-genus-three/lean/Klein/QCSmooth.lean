import QCQuartic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The homogeneous gradient and nonsingularity at every projective point. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

def kleinGrad (p : Triple) : Triple :=
  ![3*p 0^2*p 1+p 2^3, 3*p 1^2*p 2+p 0^3, 3*p 2^2*p 0+p 1^3]

theorem klein_diff (p v : Triple) :
    HasDerivAt (fun t : ℂ => klein (p+t • v)) (∑ i, kleinGrad p i * v i) 0 := by
  have q (i : Fin 3) : HasDerivAt (fun t : ℂ => (p+t • v) i) (v i) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const (v i)).const_add (p i)
  convert ((((q 0).pow 3).mul (q 1)).add (((q 1).pow 3).mul (q 2))).add
    (((q 2).pow 3).mul (q 0)) using 1
  simp [kleinGrad,Fin.sum_univ_three]
  ring

theorem klein_euler (p : Triple) : ∑ i, kleinGrad p i * p i = 4 * klein p := by
  simp [klein,kleinGrad,Fin.sum_univ_three]
  ring

private theorem cyclic_zero {x y z : ℂ} (u : 3*x^2*y + z^3 = 0)
    (v : 3*y^2*z + x^3 = 0) (w : 3*z^2*x + y^3 = 0) : x = 0 := by
  by_contra hx
  have t : 28 * x^3*y = 0 := by
    linear_combination 9*x*u+y*v-3*z*w
  have hy := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx))
  simp only [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] at v
  exact pow_ne_zero 3 hx v

theorem klein_smooth {p : Triple} (hp : p ≠ 0) : kleinGrad p ≠ 0 := by
  intro h
  have u := congrFun h 0
  have v := congrFun h 1
  have w := congrFun h 2
  apply hp
  funext i
  fin_cases i
  · exact cyclic_zero (x:=p 0) (y:=p 1) (z:=p 2) u v w
  · exact cyclic_zero (x:=p 1) (y:=p 2) (z:=p 0) v w u
  · exact cyclic_zero (x:=p 2) (y:=p 0) (z:=p 1) w u v

#print axioms klein_diff
#print axioms klein_smooth
end
end Klein.Stability.Symmetry.Canonical
