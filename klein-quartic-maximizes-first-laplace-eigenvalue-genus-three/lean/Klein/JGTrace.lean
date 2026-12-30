import HDegree

/-! # The three exact triangle lengths in the regular tetrahedron

Write c = cosh d. In the half-trace expansion the product of the
diagonal coefficient and cosh(d/2) equals c. The residual polynomial
factors over the real heptagon cubic. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000

open private Klein.Pants.heptagon_root from HDChord

private theorem twice (x : ℝ) : cosh (2*x) = 2*(cosh x)^2 - 1 := by
  rw [cosh_two_mul]
  linarith only [cosh_sq_sub_sinh_sq x]

private def Q (c : ℝ) := 32*c^5 - 16*c^4 - 32*c^3 + 20*c^2 + 2*c - 3

private theorem odd (d : ℝ) : cosh (11*d/2)+2*cosh (5*d/2) = cosh (d/2)*Q (cosh d) := by
  have step (n : ℝ) : cosh ((n+2)*d/2) = 2*cosh d*cosh (n*d/2) - cosh ((n-2)*d/2) := by
    rw [show (n+2)*d/2 = n*d/2+d by ring,show (n-2)*d/2 = n*d/2-d by ring,
      cosh_add,cosh_sub]
    ring
  have a := step 1
  have b := step 3
  have c := step 5
  have e := step 7
  have f := step 9
  norm_num [neg_div,cosh_neg] at a b c e f
  unfold Q
  rw [f,e,c,b,a]
  ring

private theorem identity {d : ℝ} (hd : 0 < d) (poly : cosh d = 1/2 + cos (2*π/7)) :
    sumTrace d (5*d) (-3*d) (-3*d) = cosh (4*d) := by
  have h := seam_identity hd poly
  rw [twice] at h
  have s : (diag d)^2 = (seam d+1)/2 := sq_sqrt (by linarith [seam_gt hd])
  have t : (offDiag d)^2 = (seam d-1)/2 := sq_sqrt (by linarith [seam_gt hd])
  have u : 2*(cosh (d/2))^2 = cosh d + 1 := by
    simpa only [show 2*(d/2)=d by ring] using (sub_eq_iff_eq_add.mp (twice (d/2)).symm)
  have a : diag d*cosh (d/2) = cosh d := by
    have e : (diag d*cosh (d/2))^2 = (cosh d)^2 := by
      rw [mul_pow,s]
      linear_combination h/4 + (seam d+1)*u/4
    exact (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (cosh_pos _).le) (cosh_pos _).le).mp e
  have root : (2*cosh d-1)^3+(2*cosh d-1)^2-2*(2*cosh d-1)-1 = 0 := by
    rw [show 2*cosh d-1=2*cos (2*π/7) by linarith]
    exact Klein.Pants.heptagon_root
  unfold sumTrace
  rw [show (5*d + -3*d + -3*d)/2 = -(d/2) by ring,
      show (-(5*d) + -3*d + -3*d)/2 = -(11*d/2) by ring,
      show (5*d - -3*d + -3*d)/2=5*d/2 by ring,
      show (5*d + -3*d - -3*d)/2=5*d/2 by ring,cosh_neg,cosh_neg,
      add_assoc,← two_mul,odd, show 4*d=2*(2*d) by ring,twice,twice]
  have e : diag d ^3 * cosh (d/2) + diag d * offDiag d ^2 * (cosh (d/2)*Q (cosh d)) =
      cosh d * (diag d ^2 + offDiag d ^2 * Q (cosh d)) := by
    linear_combination (diag d ^2 + offDiag d ^2 * Q (cosh d))*a
  rw [e,s,t]
  apply mul_left_cancel₀ (show cosh d + 1 ≠ 0 by positivity)
  let x := cosh d
  unfold Q
  linear_combination (8*x^5-8*x^3+x^2-1)*root +
    x*(1+(32*x^5-16*x^4-32*x^3+20*x^2+2*x-3))*h/2

theorem regular_key {L : ℝ} {z : Point} (a : Regular L z) (i : ℕ) (hi : i < 12)
    (k : Fin 3) :
    1/2 * Spin.trace (product z i (key k.val)) = cosh (L/2) := by
  rw [read_product,regular_triangle a.ref hi]
  have e := identity (by linarith only [a.positive] : 0 < L/8) a.polygon
  rw [show 4*(L/8)=L/2 by ring] at e
  rw [← e]
  fin_cases k <;> norm_num [key,displacement,sumTrace] <;> ring_nf

#print axioms regular_key
end
end Klein.Pants
