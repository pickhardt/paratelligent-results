import Mathlib.Data.Complex.Determinant
import WChange
import EighteenDensity

/-! # Area distortion of a marked chart

The Beltrami factor has signed determinant 1 − |μ|². Multiplication
by the conformal scale changes this by its squared norm. Together they
give the density appearing in the curvature comparison.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

def planarDet (F : ℂ → ℂ) :=
  (F 1).re * (F Complex.I).im - (F 1).im * (F Complex.I).re

theorem planarDet_eq_det (F : ℂ →ₗ[ℝ] ℂ) :
    planarDet F = LinearMap.det F := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [planarDet,LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    mul_comm]

theorem det_bel (b : ℂ) : planarDet (fun z => z + b * star z) = 1 - ‖b‖^2 := by
  simp [planarDet,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem det_scale (k : ℂ) (F : ℂ → ℂ) :
    planarDet (fun z => k * F z) = planarDet F * ‖k‖^2 := by
  simp only [planarDet,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

variable {X : Type} {p r : X → ℂ → X} {b : X → ℂ} {u : X → ℝ}

theorem Change.det (a : Change p r b u) (x : X) :
    planarDet (a.jacobian x) = Deformation.jac (b x) (u x) := by
  rw [show ⇑(a.jacobian x) = _ from funext (a.formula x),det_scale,det_bel,a.factor_norm,
    Deformation.jac,two_mul,Real.exp_add,sq (Real.exp _)]

theorem Change.area [MeasurableSpace X] (a : Change p r b u) {μ σ : Measure X}
    (small : ∀ x, ‖b x‖ ≤ 1)
    (areaLaw : μ.withDensity (fun x => ENNReal.ofReal |planarDet (a.jacobian x)|) =
      ENNReal.ofReal (4*Real.pi) • σ) :
    μ.withDensity (fun x => ENNReal.ofReal (Deformation.jac (b x) (u x))) =
      ENNReal.ofReal (4*Real.pi) • σ := by
  have h (x : X) : |planarDet (a.jacobian x)| = Deformation.jac (b x) (u x) := by
    rw [a.det]
    apply abs_of_nonneg
    have le := pow_le_pow_left₀ (norm_nonneg _) (small x) 2
    rw [one_pow] at le
    exact mul_nonneg (sub_nonneg.mpr le) (Real.exp_pos _).le
  simpa only [h] using areaLaw

#print axioms planarDet_eq_det
#print axioms det_bel
#print axioms Change.det
#print axioms Change.area
end
end Bolza.Quasi.Surface
