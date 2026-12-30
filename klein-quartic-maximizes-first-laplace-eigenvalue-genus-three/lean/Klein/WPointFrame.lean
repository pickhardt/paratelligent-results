import WPointDiff

/-! The connection in an orthonormal frame. On differentiating the
two components of a gradient, the correction is skew. It vanishes
in the derivative of the sum of squares. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {f u : ℂ → ℝ}

theorem along_grad {z : ℂ} (d : DifferentiableAt ℝ f z) (j : Bool) :
    HasDerivAt (fun t => f (Jet.along z j t)) (rpartialLine j f z) 0 :=
  (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z (Jet.direction j))
    (by simp)).differentiableAt.hasDerivAt

theorem grad_mul {z : ℂ} (hf : DifferentiableAt ℝ f z) (hu : DifferentiableAt ℝ u z)
    (j : Bool) : rgradient (fun x => f x * u x) z j =
      rgradient f z j * u z + f z * rgradient u z j := by
  have t := ((along_grad hf j).mul (along_grad hu j)).deriv
  simp only [show Jet.along z j 0 = z by simp [Jet.along]] at t
  unfold rgradient
  rw [show rpartialLine j (fun x => f x * u x) z = _ from t]
  ring

private theorem factorPartial (z : ℂ) (j : Bool) :
    rpartialLine j factor z = -Radial.coord j z := by
  have a := ((Complex.reCLM).hasFDerivAt.comp_hasDerivAt 0 (Jet.affine z (Jet.direction j)))
  have b := ((Complex.imCLM).hasFDerivAt.comp_hasDerivAt 0 (Jet.affine z (Jet.direction j)))
  have t := (((a.pow 2).add (b.pow 2)).const_sub 1).div_const 2
  have q : factor = fun w : ℂ => (1-(w.re^2+w.im^2))/2 := by
    funext w
    rw [factor,Radial.norm_identity]
  rw [q]
  apply HasDerivAt.deriv
  convert t using 1
  cases j <;> simp [Jet.direction,Complex.reCLM_apply,Complex.imCLM_apply,Radial.coord] <;> ring

theorem hess_expand (hf : ContDiff ℝ 2 f) {z : ℂ} (h : ‖z‖ < 1) (i j : Bool) :
    rgradient (fun x => rgradient f x i) z j = rhessianAt f z i j +
      Radial.coord i z * rgradient f z j -
      (if i=j then z.re * rgradient f z false + z.im * rgradient f z true else 0) := by
  change rgradient (fun x => factor x * rpartialLine i f x) z j = _
  rw [grad_mul (factor_smooth.differentiable le_rfl z)
    ((line_smooth hf i).differentiable le_rfl z)]
  have n := (Radial.factor_pos h).ne'
  cases i <;> cases j <;>
    simp [rgradient,rhessianAt,factorPartial,symbol,logD,Radial.coord] <;>
    field_simp <;> ring1

#print axioms hess_expand
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
