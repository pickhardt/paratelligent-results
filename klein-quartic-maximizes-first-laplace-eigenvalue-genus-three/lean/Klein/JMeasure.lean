import JSections

/-! # Hyperbolic volume in the four sectors of an ordered crossing -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000

namespace Deck
variable {X : Type} {lam a b c : ℝ} {W : Primitive.Weak lam X}

open Axis

/-- Area of the graph (sqrt(1+x²+y²), x, y) in the Lorentz metric. -/
def density (p : ℝ × ℝ) :=
  let d := 1+p.1^2+p.2^2
  √((1-p.1^2/d)*(1-p.2^2/d)-(p.1*p.2/d)^2)

theorem density_eq (p : ℝ × ℝ) : density p = 1/time p := by
  let d := 1+p.1^2+p.2^2
  have h : 0 < d := by unfold d; positivity
  have e : (1-p.1^2/d)*(1-p.2^2/d)-(p.1*p.2/d)^2 = 1/d := by
    field_simp
    unfold d
    ring
  change √((1-p.1^2/d)*(1-p.2^2/d)-(p.1*p.2/d)^2) = 1/√d
  rw [e,Real.sqrt_div (by norm_num),Real.sqrt_one]

def quadrant (w : Crossing a b c) (k : ℕ × ℕ) (h : ℝ × ℝ → ℝ) (r s : Bool) :=
  ∫ p, h p * (jac w ((sign r:ℝ)*sign s) *
    density (spatial w (sign r * Axis.dist k.1 p.1) (sign s * Axis.dist k.2 p.2))) ∂square

theorem sector (w : Crossing a b c) (i j : ℕ) (f g : Field)
    (r s : Bool) (hb : 0 < b) (hc : 0 < c) :
    quadrant w (i,j) (tensor f g (i,j)) r s =
      planeCell f g i j (r == s) (angle a b c) / 2 := by
  have e (p : ℝ × ℝ) :
      jac w ((sign r:ℝ)*sign s) *
        density (spatial w (sign r * Axis.dist i p.1) (sign s * Axis.dist j p.2)) =
          price w i j (r == s) p := by
    rw [density_eq, mul_one_div, price]
    cases r <;> cases s <;> norm_num [sign,time,spatial] <;> congr 3 <;> ring
  have e' (p : ℝ × ℝ) :
      tensor f g (i,j) p * (jac w ((sign r:ℝ)*sign s) *
        density (spatial w (sign r * Axis.dist i p.1) (sign s * Axis.dist j p.2))) =
        (f i p.1*g j p.2 * (2/√(rad i j (sign (r == s)) (angle a b c) p))) / 36 / 2 := by
    rw [e,price_eq _ _ _ _ _ hb hc]
    unfold tensor
    dsimp only
    ring
  unfold quadrant planeCell
  dsimp only
  simp_rw [e']
  rw [integral_div,integral_div]
#print axioms sector

end Deck
end
end Klein.Spline
