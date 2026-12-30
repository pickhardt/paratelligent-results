import JBDensity
import JBMetric
/-! # Polar and Cartesian charts for the same column

One polar expansion gives the value and two Wirtinger derivatives.
The factors converting the derivatives to hyperbolic units are
included in the signed radial coefficients. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open KDensity

def deriv (z : ℂ) (d : Bool) := (factor z:ℂ) • partialD z d

theorem grad_eq (z : ℂ) :
    ‖deriv z false‖^2 + ‖deriv z true‖^2 = gradient z := by
  simp only [deriv,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,gradient,mul_add]

theorem osc_norm (s : ℝ) : ‖osc s‖ = 1 := by
  rw [Complex.norm_def,osc,Complex.normSq_apply]
  simp only [← sq,cos_sq_add_sin_sq,sqrt_one]

structure Disk where
  point : Point
  z : ℂ
  radius : ‖z‖ = point.r
  frame : Channels
  series : F z = frame.total 0 point
  holomorphic : (2:ℂ) • (deriv z false - Complex.I • deriv z true) =
    osc (-point.θ) • frame.total 1 point
  antiholomorphic : (2:ℂ) • (deriv z false + Complex.I • deriv z true) =
    osc point.θ • frame.total (-1) point

namespace Disk
variable (d : Disk)

theorem small : ‖d.z‖ ≤ 0.301 := by rw [d.radius]; exact d.point.radius.trans (by norm_num)

theorem mass : ‖F d.z‖^2 = value d.point := by
  rw [d.series,d.frame.identity]; rfl

theorem energy :
    ‖deriv d.z false‖^2 + ‖deriv d.z true‖^2 = KDensity.energy d.point := by
  have p := congrArg (fun x : Vec => ‖x‖^2) d.holomorphic
  have q := congrArg (fun x : Vec => ‖x‖^2) d.antiholomorphic
  simp only [norm_smul,Complex.norm_ofNat,osc_norm,one_mul,mul_pow,d.frame.identity] at p q
  have e := parallelogram_law_with_norm ℂ (deriv d.z false) (Complex.I • deriv d.z true)
  simp only [← sq,norm_smul,Complex.norm_I,one_mul] at e
  unfold KDensity.energy
  linarith only [p,q,e]

#print axioms mass
#print axioms energy
end Disk
end Tiles
end
end Klein.Stability
