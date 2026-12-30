import WPointProd

/-! The three interior integrands in Green's formula and the
radial divergence identities, in the fixed trial coordinates. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {f u : ℂ → ℝ}

theorem green_div (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) (p : Faces) :
    divAt (greenField f u) p.2.val =
      (rgradient f p.2.val false * rgradient u p.2.val false +
        rgradient f p.2.val true * rgradient u p.2.val true) -
      (-rhessianAt f p.2.val false false - rhessianAt f p.2.val true true) * u p.2.val := by
  have d := hu.differentiable (by norm_num) p.2.val
  unfold divAt greenField
  rw [grad_mul d ((grad_smooth hf false).differentiable le_rfl p.2.val),
    grad_mul d ((grad_smooth hf true).differentiable le_rfl p.2.val),
    hess_expand hf p.2.property.1,hess_expand hf p.2.property.1]
  simp only [if_true,Radial.coord,Bool.false_eq_true,if_false]
  ring

theorem field_div (hf : ContDiff ℝ 2 f) (p : Faces) :
    divAt (radialField (fun x => (f x)^2)) p.2.val =
      f p.2.val * (2*cosh (pole.r p) * f p.2.val) +
      2 * (rgradient f p.2.val false * (Radial.X p.2.val * f p.2.val) +
        rgradient f p.2.val true * (Radial.Y p.2.val * f p.2.val)) := by
  have d := hf.differentiable (by norm_num) p.2.val
  rw [radial_prod p (d.pow 2),grad_sq d,grad_sq d]
  ring

theorem grad_div (hf : ContDiff ℝ 2 f) (p : Faces) :
    divAt (radialField (vSq f)) p.2.val =
      (rgradient f p.2.val false * (2*cosh (pole.r p) * rgradient f p.2.val false) +
       rgradient f p.2.val true * (2*cosh (pole.r p) * rgradient f p.2.val true)) +
      2*((rhessianAt f p.2.val false false * (Radial.X p.2.val * rgradient f p.2.val false) +
          rhessianAt f p.2.val false true * (Radial.Y p.2.val * rgradient f p.2.val false)) +
         (rhessianAt f p.2.val true false * (Radial.X p.2.val * rgradient f p.2.val true) +
          rhessianAt f p.2.val true true * (Radial.Y p.2.val * rgradient f p.2.val true))) := by
  rw [radial_prod p ((vsq_smooth hf).differentiable le_rfl p.2.val),
    grad_norm hf p.2.property.1,grad_norm hf p.2.property.1,vSq]
  ring

#print axioms green_div
#print axioms field_div
#print axioms grad_div
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
