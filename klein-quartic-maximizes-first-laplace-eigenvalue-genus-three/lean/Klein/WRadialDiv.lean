import WRadial
import WJets

/-! # Differential identities for the radial pole

The covariant Hessian of the hyperbolic cosine of distance is the
potential times the metric. The trace gives the divergence of the
radial field in the same orthonormal frame used by the trial field. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

open Filter
open scoped Topology
namespace Radial

def coord (i : Bool) (z : ℂ) : ℝ := if i then z.im else z.re
def coeff (i : Bool) : ℝ := if i then b else a
def field (i : Bool) (z : ℂ) := coord i z * (potential z + c) - coeff i

theorem field_x : field false = X := rfl
theorem field_y : field true = Y := rfl

private theorem cder (i j : Bool) (z : ℂ) :
    HasDerivAt (fun t => coord i (Jet.along z j t)) (if i=j then (1:ℝ) else 0) 0 := by
  have q : (fun t => coord i (Jet.along z j t)) =
      fun t : ℝ => coord i z + t * (if i=j then 1 else 0) := by
    funext t
    cases i <;> cases j <;> simp [coord,Jet.along,Jet.direction,Complex.real_smul]
  rw [q]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (if i=j then (1:ℝ) else 0)).const_add (coord i z)

private theorem tder (i : Bool) (z : ℂ) :
    HasDerivAt (fun t => top (Jet.along z i t)) (-2*coeff i) 0 := by
  have e := ((((cder false i z).const_mul a).const_sub c).sub
    ((cder true i z).const_mul b)).const_mul 2
  convert e using 1
  cases i <;> simp [coeff]

private theorem dder (i : Bool) (z : ℂ) :
    HasDerivAt (fun t => den (Jet.along z i t)) (-2*coord i z) 0 := by
  have e := (((cder false i z).pow 2).add ((cder true i z).pow 2)).const_sub 1
  convert e using 1
  cases i <;> simp [coord,Jet.along]

theorem factor_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < factor z := by
  rw [factor,←den_eq]
  exact half_pos (den_pos h)

theorem potential_deriv {z : ℂ} (h : ‖z‖ < 1) (i : Bool) :
    HasDerivAt (fun t => potential (Jet.along z i t)) (field i z / factor z) 0 := by
  have p : den (Jet.along z i 0) ≠ 0 := by
    simpa [Jet.along] using (den_pos h).ne'
  have d := ((tder i z).div (dder i z) p).sub_const c
  convert d using 1
  simp only [Jet.along,zero_smul,add_zero,field,factor,←den_eq,←top_eq h]
  have n := (den_pos h).ne'
  field_simp
  ring

theorem gradient_eq {z : ℂ} (h : ‖z‖ < 1) (i : Bool) :
    rgradient potential z i = field i z := by
  rw [rgradient,rpartialLine,(potential_deriv h i).deriv,mul_div_cancel₀ _ (factor_pos h).ne']

private theorem factor_deriv (z : ℂ) (j : Bool) :
    HasDerivAt (fun t => factor (Jet.along z j t)) (-coord j z) 0 := by
  have e := (dder j z).div_const 2
  simp only [den_eq] at e
  convert e using 1
  ring

private theorem field_deriv {z : ℂ} (h : ‖z‖ < 1) (i j : Bool) :
    HasDerivAt (fun t => field i (Jet.along z j t))
      ((if i=j then 1 else 0)*(potential z+c) + coord i z*(field j z / factor z)) 0 := by
  have e := ((cder i j z).mul ((potential_deriv h j).add_const c)).sub_const (coeff i)
  convert e using 1
  simp [Jet.along]

private theorem d2 {z : ℂ} (h : ‖z‖ < 1) (i j : Bool) :
    rpartialLine j (rpartialLine i potential) z =
      (((if i=j then 1 else 0)*(potential z+c) + coord i z*(field j z / factor z))*factor z +
        field i z*coord j z) / factor z^2 := by
  have b : factor (Jet.along z j 0) ≠ 0 := by
    simpa [Jet.along] using (factor_pos h).ne'
  have e := (field_deriv h i j).div (factor_deriv z j) b
  simp only [show Jet.along z j 0 = z by simp [Jet.along],mul_neg,sub_neg_eq_add] at e
  apply HasDerivAt.deriv
  apply e.congr_of_eventuallyEq
  have q : ‖Jet.along z j 0‖ < 1 := by simpa [Jet.along] using h
  have d : ContinuousAt (Jet.along z j) 0 := (Jet.affine z (Jet.direction j)).continuousAt
  filter_upwards [d.norm.eventually (gt_mem_nhds q)] with t ht
  exact (potential_deriv ht i).deriv

private theorem contraction {z : ℂ} (h : ‖z‖ < 1) :
    factor z*(potential z+c)+z.re*X z+z.im*Y z = potential z := by
  rw [factor,←den_eq,X,Y]
  have t := top_eq h
  unfold den top at *
  linear_combination -t/2

theorem hessian_eq {z : ℂ} (h : ‖z‖ < 1) (i j : Bool) :
    rhessianAt potential z i j = if i=j then cosh (radius z) else 0 := by
  rw [rhessianAt,d2 h,rpartialLine,rpartialLine,(potential_deriv h false).deriv,
    (potential_deriv h true).deriv,←potential_eq h]
  have n := (factor_pos h).ne'
  have e := contraction h
  cases i <;> cases j <;> simp [symbol,logD,coord,field_x,field_y] <;>
    field_simp <;> first | (right; ring) | linear_combination (factor z)^6 * e

theorem divergence (p : Faces) :
    rhessianAt potential p.2.val false false + rhessianAt potential p.2.val true true =
      2*cosh (pole.r p) := by
  rw [hessian_eq p.2.property.1,hessian_eq p.2.property.1,two_mul]
  rfl

#print axioms gradient_eq
#print axioms hessian_eq
#print axioms divergence
end Radial
end
end Klein.Stability.Tiles.Triangulation.Standard
