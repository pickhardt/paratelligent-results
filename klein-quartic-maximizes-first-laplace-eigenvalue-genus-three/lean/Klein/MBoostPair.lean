import MGSurvey

/-! # Two seams separated by one cuff displacement

For the product of two boosts with an intervening diagonal translation,
the difference of the diagonal and off-diagonal products is one. Their
sum gives the hyperbolic cosine law with the signed cuff displacement. -/
namespace Klein.CuffCost
open Box Box.Spin Pants Pants.Weave.Development Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000

private theorem positive_mul {A B : Mat} (ha : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i j, 0 ≤ B i j) (i j : Bool) : 0 ≤ mul A B i j :=
  add_nonneg (mul_nonneg (ha i false) (hb false j)) (mul_nonneg (ha i true) (hb true j))

private theorem positive_boost {a : ℝ} (ha : 0 ≤ a) (i j : Bool) : 0 ≤ boost a i j := by
  rw [boost]
  split
  · exact (cosh_pos _).le
  · exact sinh_nonneg_iff.mpr (by linarith only [ha])

private theorem positive_diag (w : ℝ) (i j : Bool) : 0 ≤ diagonal w i j := by
  rw [diagonal]
  split
  · exact (exp_pos _).le
  · exact le_rfl

private theorem entries (A B C D U V : ℝ) (a : A^2-B^2 = 1)
    (b : C^2-D^2 = 1) (uv : U*V = 1) :
    let p := (A*U*C + B*V*D) * (B*U*D + A*V*C)
    let q := (A*U*D + B*V*C) * (B*U*C + A*V*D)
    p = 1 + q ∧
      1 + 2*q = (A^2+B^2)*(C^2+D^2) + (2*B*A)*(2*D*C)*((V^2+U^2)/2) := by
  intro p q
  have det : p = 1 + q := by
    calc
      p = (A^2-B^2)*(C^2-D^2)*(U*V) + q := by unfold p q; ring
      _ = 1 + q := by rw [a,b,uv,one_mul,one_mul]
  refine ⟨det,?_⟩
  calc
    1 + 2*q = p + q := by rw [det]; ring
    _ = (A^2+B^2)*(C^2+D^2)*(U*V) + (2*B*A)*(2*D*C)*((V^2+U^2)/2) := by
      unfold p q
      ring
    _ = _ := by rw [uv,mul_one]

private theorem double (a : ℝ) :
    cosh a = cosh (a/2)^2 + sinh (a/2)^2 ∧ sinh a = 2*sinh (a/2)*cosh (a/2) := by
  have c := cosh_two_mul (a/2)
  have s := sinh_two_mul (a/2)
  rw [show 2*(a/2) = a by ring] at c s
  exact ⟨c,s⟩

theorem pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) :
    let M := mul (mul (boost a) (diagonal w)) (boost b)
    (∀ i j, 0 ≤ M i j) ∧ M false false * M true true = 1 + M false true * M true false ∧
      1 + 2 * (M false true * M true false) =
        Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b * Real.cosh w := by
  refine ⟨positive_mul (positive_mul (positive_boost ha) (positive_diag w)) (positive_boost hb),?_⟩
  have uv : exp (-1/2*w) * exp (1/2*w) = 1 := by
    rw [← exp_add,show -1/2*w + 1/2*w = 0 by ring,exp_zero]
  have cw : cosh w = (exp (1/2*w)^2 + exp (-1/2*w)^2)/2 := by
    rw [cosh_eq,pow_two,pow_two,←exp_add,←exp_add,
      show 1/2*w + 1/2*w = w by ring,show -1/2*w + -1/2*w = -w by ring]
  simp only [mul,boost,diagonal,Box.Tetra.orientation,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,mul_zero,zero_add,add_zero]
  rw [(double a).1,(double b).1,(double a).2,(double b).2,cw]
  exact entries _ _ _ _ _ _ (cosh_sq_sub_sinh_sq (a/2)) (cosh_sq_sub_sinh_sq (b/2)) uv

#print axioms pair
end
end Klein.CuffCost
