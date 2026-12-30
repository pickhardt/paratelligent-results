import HHSurface

/-! # Annular Jensen from three or six lifted corners

Write p for half the log-tangent jump, h for half the signed
Busemann increment, and a for half the exterior turn. The feasible
region is midpoint convex by the two-dimensional Cauchy inequality.
For three terms we adjoin a fourth at the target angle and height
with the least feasible p. This avoids differentiation at zero.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace Annulus

structure Bound (p h a : ℝ) : Prop where
  pos : 0 ≤ p
  angle : 0 ≤ a
  acute : a < π/2
  value : cosh h ≤ cos a * cosh p

namespace Bound
variable {p q r h k l a b c : ℝ}

private theorem prod (u : Bound p h a) (v : Bound q k b) :
    sinh h * sinh k + sin a * sin b ≤ cos a * cos b * (sinh p * sinh q) := by
  have norm {p h a} (x : Bound p h a) :
      sinh h ^ 2 + sin a ^ 2 ≤ cos a ^ 2 * sinh p ^ 2 := by
    rw [sinh_sq,sinh_sq]
    linarith only [pow_le_pow_left₀ (cosh_pos _).le x.value 2,sin_sq_add_cos_sq a]
  have t := mul_le_mul (norm u) (norm v) (by positivity) (by positivity)
  have d : (sinh h * sinh k + sin a * sin b)^2 ≤
      (cos a * cos b * (sinh p * sinh q))^2 := by
    linarith only [t,sq_nonneg (sinh h * sin b - sinh k * sin a)]
  have w : 0 ≤ cos a * cos b * (sinh p * sinh q) :=
    mul_nonneg (mul_nonneg
      (cos_nonneg_of_mem_Icc ⟨by linarith only [pi_pos,u.angle],u.acute.le⟩)
      (cos_nonneg_of_mem_Icc ⟨by linarith only [pi_pos,v.angle],v.acute.le⟩))
      (mul_nonneg (sinh_nonneg_iff.mpr u.pos) (sinh_nonneg_iff.mpr v.pos))
  exact le_trans (le_abs_self _) ((sq_le_sq.mp d).trans_eq (abs_of_nonneg w))

theorem half (u : Bound p h a) (v : Bound q k b) :
    Bound ((p+q)/2) ((h+k)/2) ((a+b)/2) := by
  have lo : 0 ≤ (a+b)/2 := by linarith only [u.angle,v.angle]
  have hi : (a+b)/2 < π/2 := by linarith only [u.acute,v.acute]
  refine ⟨by linarith only [u.pos,v.pos],lo,hi,?_⟩
  have cospos : 0 ≤ cos ((a+b)/2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [lo,pi_pos],hi.le⟩
  have eq (x y : ℝ) : 2 * cosh ((x+y)/2)^2 = 1 + cosh x * cosh y + sinh x * sinh y := by
    have h := cosh_two_mul ((x+y)/2)
    rw [show 2*((x+y)/2) = x+y by ring,cosh_add,sinh_sq] at h
    linarith only [h]
  have t : 2*cos ((a+b)/2)^2 = 1 + cos a*cos b - sin a*sin b := by
    have m := cos_two_mul ((a+b)/2)
    rw [show 2*((a+b)/2) = a+b by ring,cos_add] at m
    linarith only [m]
  have z : 0 ≤ cos ((a+b)/2)^2 - cos a * cos b := by
    have m := cos_le_one (a-b)
    rw [cos_sub] at m
    linarith only [t,m]
  have y := mul_nonneg z (sub_nonneg.mpr (one_le_cosh (p+q)))
  rw [cosh_add] at y
  have u1 := mul_le_mul u.value v.value (cosh_pos _).le ((cosh_pos _).le.trans u.value)
  have a1 : cosh ((h+k)/2)^2 ≤ (cos ((a+b)/2) * cosh ((p+q)/2))^2 := by
    linarith only [u1,prod u v,eq h k,congrArg (cos ((a+b)/2)^2 * ·) (eq p q),y,t]
  exact le_trans (le_abs_self _) ((sq_le_sq.mp a1).trans_eq
    (abs_of_nonneg (mul_nonneg cospos (cosh_pos _).le)))

private theorem threshold (h a : ℝ) (lo : 0 ≤ a) (hi : a < π/2) :
    ∃ p, Bound p h a ∧ cosh h = cos a * cosh p := by
  have pos := cos_pos_of_mem_Ioo (show a ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [lo,pi_pos],hi⟩)
  let t := 2*cosh h / cos a
  have tp : 0 ≤ t := by unfold t; positivity
  have lower : cos a * cosh 0 ≤ cosh h := by
    rw [cosh_zero,mul_one];exact (cos_le_one a).trans (one_le_cosh h)
  have upper : cosh h ≤ cos a * cosh t := by
    have e : t * cos a = 2*cosh h := div_mul_cancel₀ _ pos.ne'
    have v : t ≤ 2*cosh t := by rw [cosh_eq];linarith only [add_one_le_exp t,exp_pos (-t)]
    linarith only [mul_le_mul_of_nonneg_right v pos.le,e]
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc tp (show ContinuousOn
    (fun x => cos a * cosh x) (Set.Icc 0 t) from (continuous_const.mul continuous_cosh).continuousOn)
      (show cosh h ∈ Set.Icc (cos a*cosh 0) (cos a*cosh t) from ⟨lower,upper⟩)
  exact ⟨p,⟨hp.1,lo,hi,e.ge⟩,e.symm⟩

theorem third (u : Bound p h a) (v : Bound q k b) (w : Bound r l c) :
    Bound ((p+q+r)/3) ((h+k+l)/3) ((a+b+c)/3) := by
  obtain ⟨d,m,e⟩ := threshold ((h+k+l)/3) ((a+b+c)/3)
    (by linarith only [u.angle,v.angle,w.angle]) (by linarith only [u.acute,v.acute,w.acute])
  have x := (u.half v).half (w.half m)
  have ident (a b c : ℝ) : ((a+b)/2+(c+(a+b+c)/3)/2)/2 = (a+b+c)/3 := by ring
  rw [ident,ident] at x
  have pos := cos_pos_of_mem_Ioo (show (a+b+c)/3 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [m.angle,pi_pos],m.acute⟩)
  have k' := le_of_mul_le_mul_left (e.ge.trans x.value) pos
  rw [cosh_le_cosh,abs_of_nonneg m.pos,abs_of_nonneg x.pos] at k'
  exact ⟨by linarith only [k',m.pos],m.angle,m.acute,e.le.trans
    (mul_le_mul_of_nonneg_left (Circuit.mono m.pos (by linarith only [k'])) pos.le)⟩

#print axioms half
#print axioms third
end Bound
end Annulus
end
end Klein.Primitive
