import NextProject

/-! # The eight translation parameters in the quartic field

After the first turn the factor √2 in the axial offset cancels.
The other directions follow by quarter and half turns. -/
namespace Bolza.Quasi.Mirrors.Oct
open Triangle (a b b_bounds)
open Complex (I)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "u" => (a:ℂ)

private theorem root : 1 + a^2 = Real.sqrt 2 := by
  rw [show a^2 = b from Real.sq_sqrt b_bounds.1.le]
  unfold b
  ring

private theorem two : (1 + a^2)^2 = 2 := by
  rw [root,Real.sq_sqrt (by norm_num)]

theorem quartic : u^4 + 2*u^2 - 1 = 0 := by
  have h : a^4 + 2*a^2 - 1 = 0 := by linear_combination two
  exact_mod_cast h

private theorem off : axialOffset = (1+a^2)*a := by
  rw [axialOffset,div_eq_iff (by positivity : 1+a^2 ≠ 0)]
  linear_combination -a * two

theorem dir0 : dir 0 = (1+u^2)*u := by
  change (axialOffset:ℂ) = _
  exact_mod_cast off

theorem dir1 : dir 1 = u*(1-I) := by
  change spin (dir 0) = _
  rw [spin,dir0]
  have h : ((Real.sqrt 2/2:ℝ):ℂ)*(1+u^2) = 1 := by
    have r : Real.sqrt 2/2*(1+a^2) = 1 := by
      rw [root]
      linear_combination (1/2)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast r
  linear_combination u * (1-I) * h

theorem dir2 : dir 2 = -I*((1+u^2)*u) := by
  change spin (spin (dir 0)) = _
  rw [spin_twice,dir0]

theorem dir3 : dir 3 = -u*(1+I) := by
  change spin (spin (dir 1)) = _
  rw [spin_twice,dir1]
  linear_combination u * Complex.I_sq

theorem dir4 : dir 4 = -((1+u^2)*u) := by
  change spin (spin (spin (spin (dir 0)))) = _
  rw [spin_four,dir0]

theorem dir5 : dir 5 = -(u*(1-I)) := by
  change spin (spin (spin (spin (dir 1)))) = _
  rw [spin_four,dir1]

theorem dir6 : dir 6 = I*((1+u^2)*u) := by
  change spin (spin (spin (spin (dir 2)))) = _
  rw [spin_four,dir2,neg_mul,neg_neg]

theorem dir7 : dir 7 = u*(1+I) := by
  change spin (spin (spin (spin (dir 3)))) = _
  rw [spin_four,dir3,neg_mul,neg_neg]

#print axioms quartic
#print axioms dir7
end
end Bolza.Quasi.Mirrors.Oct
