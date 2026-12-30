import TwentyLift
import TwentyDiskRel

/-! # Replacing centrality by a single axial period

For the real-axis translation τ, disk reflection satisfies
C (-C z) = τ (-z). Hence the equation f ∘ τ = f is precisely what
makes the half-turn commute with the mirror after projection. -/
namespace Bolza.Quasi.Mirrors
open Triangle (a)
noncomputable section
set_option maxHeartbeats 1900000

def axialOffset : ℝ := 2*a/(1+a^2)
def axial (z : ℂ) := (z + (axialOffset : ℂ))/(1 + (axialOffset : ℂ)*z)

theorem circle_half {z : ℂ} (h : ‖z‖ < 1) :
    circle (-(circle z)) = axial (-z) := by
  have d := circle_den (star_inside h)
  rw [star_star] at d
  have s : 1+(a : ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : (1+a^2:ℝ) ≠ 0)
  rw [circle,star_neg,circle_star h,circle,star_star,axial,axialOffset,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  have u : (a:ℂ) - -(((a:ℂ)-z)/(1-(a:ℂ)*z)) =
      (2*a-(1+(a:ℂ)^2)*z)/(1-(a:ℂ)*z) := by field_simp; ring
  have v : 1 - (a:ℂ) * -(((a:ℂ)-z)/(1-(a:ℂ)*z)) =
      (1+(a:ℂ)^2-2*a*z)/(1-(a:ℂ)*z) := by field_simp; ring
  have j : -z + 2*(a:ℂ)/(1+(a:ℂ)^2) =
      (2*a-(1+(a:ℂ)^2)*z)/(1+(a:ℂ)^2) := by field_simp; ring
  have k : 1 + 2*(a:ℂ)/(1+(a:ℂ)^2) * -z =
      (1+(a:ℂ)^2-2*a*z)/(1+(a:ℂ)^2) := by field_simp; ring
  rw [u,v,j,k,div_div_div_cancel_right₀ d,div_div_div_cancel_right₀ s]

theorem axial_inside {z : ℂ} (h : ‖z‖ < 1) : ‖axial z‖ < 1 := by
  have e := circle_half (z:=-z) (by rw [norm_neg]; exact h)
  rw [neg_neg] at e
  rw [← e]
  apply circle_inside
  rw [norm_neg]
  exact circle_inside (by rw [norm_neg]; exact h)

variable {X : Type} {f : ℂ → X} {F R C : X → X}

private theorem turn_half (rot : ∀ z, ‖z‖ < 1 → R (f z) = f (spin z))
    {z : ℂ} (hz : ‖z‖ < 1) :
    R (R (R (R (f z)))) = f (-z) := by
  rw [rot _ hz,rot _ (spin_inside hz),rot _ (spin_inside (spin_inside hz)),
    rot _ (spin_inside (spin_inside (spin_inside hz))),spin_four]

theorem Lifts.of_period (onto : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x)
    (flip : ∀ z, ‖z‖ < 1 → F (f z) = f (star z))
    (rot : ∀ z, ‖z‖ < 1 → R (f z) = f (spin z))
    (cross : ∀ z, ‖z‖ < 1 → C (f z) = f (circle z))
    (period : ∀ z, ‖z‖ < 1 → f (axial z) = f z) :
    Lifts f F R C := by
  refine ⟨flip,rot,cross,?_⟩
  intro x
  obtain ⟨w,hw,rfl⟩ := onto x
  have u := circle_inside hw
  have v : ‖-(circle w)‖ < 1 := by rw [norm_neg]; exact u
  have e := circle_half u
  rw [circle_involution hw] at e
  rw [turn_half rot hw,cross _ (by rw [norm_neg]; exact hw),cross _ hw,turn_half rot u,e,period _ v]

theorem Lifts.period (a : Lifts f F R C) {z : ℂ} (h : ‖z‖ < 1) :
    f (axial z) = f z := by
  have n : ‖-z‖ < 1 := by rw [norm_neg]; exact h
  have u := circle_inside n
  have v : ‖-(circle (-z))‖ < 1 := by rw [norm_neg]; exact u
  have e := circle_half n
  rw [neg_neg] at e
  rw [← e,← a.cross _ v,← a.half u,a.central,a.cross _ u,circle_involution n,
    a.half n,neg_neg]

#print axioms Lifts.of_period
#print axioms Lifts.period
end
end Bolza.Quasi.Mirrors
