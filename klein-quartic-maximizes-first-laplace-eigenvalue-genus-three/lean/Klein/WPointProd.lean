import WPointFrame

/-! Pointwise product formulas for divergence in the two-dimensional
unit frame. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {f u : ℂ → ℝ}

private theorem coord_diff (i : Bool) (z : ℂ) :
    HasDerivAt (fun t => Radial.coord i (Jet.along z i t)) 1 0 := by
  have e : (fun t => Radial.coord i (Jet.along z i t)) = fun t : ℝ => Radial.coord i z + t := by
    funext t
    cases i <;> simp [Radial.coord,Jet.along,Jet.direction,Complex.real_smul]
  rw [e]
  exact (hasDerivAt_id' _).const_add _

private theorem diag {z : ℂ} (h : ‖z‖ < 1) (i : Bool) :
    rgradient (Radial.field i) z i = factor z * (Radial.potential z + Radial.c) +
      Radial.coord i z * Radial.field i z := by
  have e := (((coord_diff i z).mul ((Radial.potential_deriv h i).add_const Radial.c)).sub_const
    (Radial.coeff i)).deriv
  simp only [show Jet.along z i 0 = z by simp [Jet.along],one_mul] at e
  rw [rgradient,show rpartialLine i (Radial.field i) z = _ from e]
  have n := (Radial.factor_pos h).ne'
  field_simp
  ring

theorem radial_div (p : Faces) : divAt Radial.field p.2.val = 2*cosh (pole.r p) := by
  let z := p.2.val
  have h : ‖z‖ < 1 := p.2.property.1
  have eq : cosh (pole.r p) = Radial.potential z := (Radial.potential_eq h).symm
  change divAt Radial.field z = _
  rw [divAt,diag h,diag h,eq,Radial.field_x,Radial.field_y]
  have t := Radial.top_eq h
  rw [factor,← Radial.den_eq]
  unfold Radial.den Radial.top Radial.coord Radial.X Radial.Y at *
  simp only [if_true,Bool.false_eq_true,if_false]
  linear_combination -t

theorem radial_prod (p : Faces) (hu : DifferentiableAt ℝ u p.2.val) :
    divAt (radialField u) p.2.val = u p.2.val * (2*cosh (pole.r p)) +
      (Radial.X p.2.val * rgradient u p.2.val false +
        Radial.Y p.2.val * rgradient u p.2.val true) := by
  rw [←radial_div p,divAt,divAt]
  unfold radialField
  rw [grad_mul ((force_smooth false _ p.2.property.1).differentiableAt le_rfl) hu,
    grad_mul ((force_smooth true _ p.2.property.1).differentiableAt le_rfl) hu,
    Radial.field_x,Radial.field_y]
  ring

theorem grad_sq {z : ℂ} (hf : DifferentiableAt ℝ f z) (i : Bool) :
    rgradient (fun x => (f x)^2) z i = 2 * f z * rgradient f z i := by
  simp only [sq]
  rw [grad_mul hf hf]
  ring

theorem grad_norm (hf : ContDiff ℝ 2 f) {z : ℂ} (h : ‖z‖ < 1) (j : Bool) :
    rgradient (vSq f) z j = 2*(rgradient f z false * rhessianAt f z false j +
      rgradient f z true * rhessianAt f z true j) := by
  have a := (grad_smooth hf false).differentiable le_rfl z
  have b := (grad_smooth hf true).differentiable le_rfl z
  have ad := along_grad (a.pow 2) j
  have bd := along_grad (b.pow 2) j
  have eq : rgradient (vSq f) z j =
      rgradient (fun x => rgradient f x false ^ 2) z j +
      rgradient (fun x => rgradient f x true ^ 2) z j := by
    unfold rgradient
    rw [←mul_add]
    exact congrArg _ (ad.add bd).deriv
  rw [eq,grad_sq a,grad_sq b,hess_expand hf h,hess_expand hf h]
  cases j <;> simp [Radial.coord] <;> ring

#print axioms grad_norm
#print axioms radial_prod
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
