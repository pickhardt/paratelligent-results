import KBack

/-! # Jacobian of the inverse chart

The ordinary real determinant is the difference of the squared moduli
of the two Wirtinger derivatives. The two chart derivatives are mutual
inverses at the center.
-/
namespace Bolza.Quasi.Surface.Curv
open Poincare Complex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

theorem det_deriv (H : ℂ → ℂ) (z : ℂ) :
    ‖D (-I) H z‖^2 - ‖D I H z‖^2 = planarDet (fderiv ℝ H z) := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp [planarDet,D,mul_re,mul_im]
  ring

theorem det_product {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (a : SmoothCharts p r) (d : Tube.Centered r) {b : X → ℂ} {u : X → ℝ}
    (m : Change p r b u) (x : X) :
    Deformation.jac (b x) (u x) * (‖D (-I) (back a x) 0‖^2 - ‖D I (back a x) 0‖^2) = 1 := by
  have f : HasFDerivAt (a.disk x) (a.jacobian x) (back a x 0) := by
    rw [back_zero]
    exact a.disk_deriv x
  have h := ((back_smooth a x).differentiableAt (by norm_num)).hasFDerivAt
  have t := (f.comp 0 h).unique
    ((hasFDerivAt_id (𝕜:=ℝ) (0:ℂ)).congr_of_eventuallyEq (disk_right a d x))
  have l : (a.jacobian x).toLinearMap.comp (fderiv ℝ (back a x) 0).toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap t
  rw [det_deriv,← m.det,a.jacobian_unique d m x]
  change planarDet (a.jacobian x).toLinearMap *
    planarDet (fderiv ℝ (back a x) 0).toLinearMap = 1
  rw [planarDet_eq_det,planarDet_eq_det,← LinearMap.det_comp,l,LinearMap.det_id]

#print axioms det_product
end
end Bolza.Quasi.Surface.Curv
