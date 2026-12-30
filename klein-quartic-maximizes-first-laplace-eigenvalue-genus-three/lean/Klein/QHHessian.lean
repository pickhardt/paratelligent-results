import QINormal
import QSMatrix

/-! The determinant of one third of the Hessian matrix is twice the
sextic cutting out the flexes. Polarizing the cubic differential gives
its exact transformation law for arbitrary linear representatives. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

def kleinHess (p : Triple) : ℂ :=
  5*p 0^2*p 1^2*p 2^2 - p 0^5*p 2 - p 1^5*p 0 - p 2^5*p 1

private def matrixH (p : Triple) : M :=
  ![![2*p 0*p 1,p 0^2,p 2^2],
    ![p 0^2,2*p 1*p 2,p 1^2],
    ![p 2^2,p 1^2,2*p 2*p 0]]

private theorem det_hess (p : Triple) : det (matrixH p) = 2*kleinHess p := by
  simp [matrixH,det,kleinHess]
  ring

private def pairH (p v w : Triple) := ∑ i, v i * paint (matrixH p) w i

private theorem polar (p v w : Triple) :
    6 * pairH p v w = dK (p+v) w - dK (p+(-1:ℂ) • v) w - 2*dK v w := by
  simp [dK,kleinGrad,pairH,paint,matrixH,Fin.sum_univ_three]
  ring

private theorem dK_change (r : Automorphism) (p w : Triple) :
    dK (paint r.A p) (paint r.A w) = r.factor * dK p w := by
  apply (klein_diff (paint r.A p) (paint r.A w)).unique
  apply ((klein_diff p w).const_mul r.factor).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    change _ = r.factor * klein (p + t • w)
    rw [← r.factor_eq,paint_add,paint_smul]

private theorem pairH_change (r : Automorphism) (p v w : Triple) :
    pairH (paint r.A p) (paint r.A v) (paint r.A w) = r.factor * pairH p v w := by
  apply mul_left_cancel₀ (by norm_num : (6:ℂ) ≠ 0)
  rw [polar,mul_left_comm (6:ℂ),polar,← paint_smul,← paint_add,← paint_add,
    dK_change,dK_change,dK_change]
  ring

private def unitV (i : Fin 3) : Triple := fun j => if j=i then 1 else 0

private theorem hess_change (r : Automorphism) (p : Triple) :
    mult (fun i j => r.A j i) (mult (matrixH (paint r.A p)) r.A) =
      r.factor • matrixH p := by
  funext i j
  simpa [pairH,paint,unitV,mult] using pairH_change r p (unitV i) (unitV j)

private theorem det_flip (A : M) : det (fun i j => A j i) = det A := by
  simp only [det]
  ring

theorem hess_transform (r : Automorphism) (p : Triple) :
    det r.A^2 * kleinHess (paint r.A p) = r.factor^3 * kleinHess p := by
  have u := congrArg det (hess_change r p)
  rw [det_mult,det_mult,det_flip,Automorphism.scaled_det,det_hess,det_hess] at u
  linear_combination u/2

theorem hess_image (r : Automorphism) : kleinHess (paint r.A ![1,0,0]) = 0 := by
  apply (mul_eq_zero.mp (show det r.A^2 * kleinHess (paint r.A ![1,0,0]) = 0 by
    rw [hess_transform]
    simp [kleinHess])).resolve_left (pow_ne_zero _ r.nonsingular)

#print axioms hess_transform
#print axioms hess_image
end
end Klein.Stability.Tiles.Triangulation
