import MomentReference

/-! # The two cubic densities in conformal coordinates

Each gradient supplies one radial defect. The two factors cancel
the square in the area element. Multiplication by −i converts the
even variation to the imaginary contraction, with the same sign as
the real contraction of the odd variation. -/
namespace Bolza.Moment
open Cub.Trace
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16500
attribute [local irreducible] reg

private theorem cubic (d q f h : ℝ) (a b c : ℂ) :
    variation (a / (q:ℂ)) ((d:ℂ)*b/(f:ℂ)) ((d:ℂ)*c/(h:ℂ)) =
      -2 * (d^2/(q*f*h)) * (a*b*c).re := by
  have eq : a/(q:ℂ) * ((d:ℂ)*b/(f:ℂ)) * ((d:ℂ)*c/(h:ℂ)) =
      ((d^2/(q*f*h) : ℝ) : ℂ) * (a*b*c) := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [variation,eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem split (d q f : ℝ) (a b c : ℂ) :
    variation (-Complex.I * a / (q:ℂ)) ((d:ℂ)*b/(f:ℂ)) ((d:ℂ)*c/(f:ℂ)) =
      -2 * (d^2/(q*f*f)) * (a*b*c).im := by
  rw [cubic, mul_assoc (-Complex.I) a b, mul_assoc (-Complex.I) (a*b) c, Complex.mul_re]
  simp

private theorem cancel_area (j d v t : ℝ) (hd : d ≠ 0) :
    j*(4/d^2)*96*(-2*(d^2/t)*v) = 96*j*(-8*v)/t := by
  calc
    _ = j*((4/d^2)*d^2)*96*(-2*v)/t := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hd)]; ring

private theorem left_eq (d h : ℝ) (b c : ℂ) :
    (-Real.sqrt 3 / 2 : ℝ) • ((d:ℂ)*b/(h:ℂ)) + (-(1:ℝ)/2) • ((d:ℂ)*c/(h:ℂ)) =
      (d:ℂ)*(-((Real.sqrt 3/2:ℝ):ℂ)*b-((1/2:ℝ):ℂ)*c)/(h:ℂ) := by
  rw [Complex.real_smul,Complex.real_smul]
  push_cast
  ring

private theorem right_eq (d h : ℝ) (b c : ℂ) :
    (-Real.sqrt 3 / 2 : ℝ) • ((d:ℂ)*b/(h:ℂ)) + ((1:ℝ)/2) • ((d:ℂ)*c/(h:ℂ)) =
      (d:ℂ)*(-((Real.sqrt 3/2:ℝ):ℂ)*b+((1/2:ℝ):ℂ)*c)/(h:ℂ) := by
  rw [Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem ref_signed (r : TrialIntegrals) (x y : ℝ) (hd : defect x y ≠ 0) :
    area x y * 96 * (reference r x y).signed = weight x y * firstSplit x y / (3*r.q*r.f^2) := by
  let j := Triangle.jac Triangle.P Triangle.Q (x,y)
  change j * (4 / defect x y ^ 2) * 96 * _ = 96*j * _ / _
  unfold State.signed firstSplit
  simp only [reference,split,Complex.sub_im,Complex.add_im]
  rw [← mul_add,← mul_sub,← mul_div_assoc,cancel_area j _ _ _ hd]
  ring

theorem ref_coupling (r : TrialIntegrals) (x y : ℝ) (hd : defect x y ≠ 0) :
    area x y * 96 * (reference r x y).coupling = weight x y * mixed x y / (r.q*r.f*r.h) := by
  let j := Triangle.jac Triangle.P Triangle.Q (x,y)
  change j * (4 / defect x y ^ 2) * 96 * _ = 96*j * _ / _
  unfold State.coupling State.left State.right mixed
  simp only [reference,left_eq,right_eq,cubic,Complex.add_re]
  rw [← mul_add,← mul_add,cancel_area j _ _ _ hd]

#print axioms ref_signed
#print axioms ref_coupling
end
end Bolza.Moment
