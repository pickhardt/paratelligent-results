import JGIntegral

/-! # Seam length from the signed peripheral relation in SL₂

Normalize a common perpendicular to the real boost through i. The
two adjacent peripheral translations run in opposite directions.
With positive trace lifts the third boundary has negative trace
in their product. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Development
open Box.Spin

def boost (s : ℝ) : Mat :=
  fun i j => if i=j then cosh (s/2) else sinh (s/2)

theorem same (s : ℝ) (p : 0 ≤ s) : boost s = hexagon (cosh s) := by
  have h : cosh s = cosh (s/2)^2+sinh (s/2)^2 := by
    simpa only [show 2*(s/2)=s by ring] using cosh_two_mul (s/2)
  have e : (cosh s + 1)/2 = cosh (s/2)^2 := by linarith only [h,cosh_sq_sub_sinh_sq (s/2)]
  have f : (cosh s - 1)/2 = sinh (s/2)^2 := by linarith only [h,cosh_sq_sub_sinh_sq (s/2)]
  funext i j
  cases i <;> cases j <;>
    simp [boost,hexagon,orientation,←sub_eq_add_neg,e,f,sqrt_sq (cosh_pos _).le,
      sqrt_sq (sinh_nonneg_iff.mpr (show 0 ≤ s/2 by linarith))]

theorem peripheral_trace (a b s : ℝ) :
    trace (mul (mul (mul (diagonal (2*a)) (boost s)) (diagonal (-2*b))) (boost (-s))) =
      2*(cosh a*cosh b - cosh s*(sinh a*sinh b)) := by
  have d : cosh s = cosh (s/2)^2+sinh (s/2)^2 := by
    simpa only [show 2*(s/2)=s by ring] using cosh_two_mul (s/2)
  simp only [trace,mul,boost,diagonal,orientation,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,neg_div,sinh_neg,cosh_neg]
  rw [show -(1/2)*(2*a) = -a by ring,show 1/2*(2*a) = a by ring,
    show -(1/2)*(-2*b) = b by ring,show 1/2*(-2*b) = -b by ring]
  rw [d,cosh_eq a,cosh_eq b,sinh_eq a,sinh_eq b]
  linear_combination ((exp a + exp (-a))*(exp b + exp (-b))/2) *
    cosh_sq_sub_sinh_sq (s/2)

def Peripheral (a b k s : ℝ) :=
  trace (mul (mul (mul (diagonal (2*a)) (boost s)) (diagonal (-2*b))) (boost (-s))) =
    -2*cosh k

theorem hex {a b k s : ℝ} (p : Peripheral a b k s) :
    cosh s*(sinh a * sinh b) = cosh a*cosh b + cosh k := by
  unfold Peripheral at p
  rw [peripheral_trace] at p
  linarith only [p]

#print axioms hex
end Development

end
end Klein.Pants.Weave

