import IGreenSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Energy of a circle-valued test function

The two real components of exp(i t f) have constant total squared
amplitude. The sum of their energies is t² times the energy of f. -/
namespace Bolza.Quasi.Surface
open Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {X : Type} {p : X → ℂ → X} {f : X → ℝ}

theorem c2_sin (h : C2 p f) (t : ℝ) : C2 p (fun x => Real.sin (t * f x)) :=
  fun x => (contDiffAt_const.mul (h x)).sin

theorem c2_cos (h : C2 p f) (t : ℝ) : C2 p (fun x => Real.cos (t * f x)) :=
  fun x => (contDiffAt_const.mul (h x)).cos

private theorem grad_of_scale {g : X → ℝ} {x : X} {r : ℝ}
    (d : HasFDerivAt (chart p g x) (r • fderiv ℝ (chart p f x) 0) 0) :
    grad p g x = r • grad p f x := by
  simp only [grad,chartJet,dir,d.fderiv,ContinuousLinearMap.smul_apply]
  apply Complex.ext <;> simp [Complex.real_smul]

theorem grad_trig [TopologicalSpace X] (c : Tube.Centered p) (h : C2 p f) (t : ℝ) (x : X) :
    ‖grad p (fun y => Real.sin (t * f y)) x‖^2 +
      ‖grad p (fun y => Real.cos (t * f y)) x‖^2 = t^2 * ‖grad p f x‖^2 := by
  have a := ((h x).differentiableAt (by norm_num)).hasFDerivAt.const_mul t
  have b : chart p f x 0 = f x := by simp [chart,Tube.scaled,c.center]
  have s : grad p (fun y => Real.sin (t * f y)) x =
      (Real.cos (t * f x) * t) • grad p f x := by
    apply grad_of_scale
    rw [← b,mul_smul]
    exact a.sin
  have k : grad p (fun y => Real.cos (t * f y)) x =
      (-Real.sin (t * f x) * t) • grad p f x := by
    apply grad_of_scale
    rw [← b,mul_smul]
    exact a.cos
  rw [s,k,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow (|_|),
    sq_abs,sq_abs]
  linear_combination (t^2 * ‖grad p f x‖^2) * Real.sin_sq_add_cos_sq (t * f x)

#print axioms grad_trig
#print axioms c2_sin
#print axioms c2_cos
end
end Bolza.Quasi.Surface
