import YCancelShear
import XChain

/-! # The mixed entry in a centered disk chart

At the center of the disk the Christoffel symbols vanish and unit
directions have Euclidean speed one half. Rotating the trace-free
Hessian through an axial frame doubles the angle. In strip coordinates
the second derivative of the chart cancels the connection term. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}

def centerStrain (f : ℂ → ℝ) : ℂ :=
  ⟨(secondAt f 0 1 1 - secondAt f 0 Complex.I Complex.I)/8, secondAt f 0 1 Complex.I /4⟩

private theorem rotate_entry (a : Axial) (X Y : ℝ) :
    ∃ b : ℝ, (⟨X,Y⟩ : ℂ) = localMatrix a b
      (a.sign * ((a.c^2 - a.s^2) * Y - 2 * a.c * a.s * X)) := by
  refine ⟨(a.c^2 - a.s^2) * X + 2 * a.c * a.s * Y,?_⟩
  unfold localMatrix
  rw [←mul_assoc a.sign a.sign,←sq,a.orientation,one_mul]
  apply Complex.ext
  · calc
      _ = X * (a.c^2+a.s^2)^2 := by rw [a.unit,one_pow,mul_one]
      _ = _ := by simp [pow_two]; ring
  · calc
      _ = Y * (a.c^2+a.s^2)^2 := by rw [a.unit,one_pow,mul_one]
      _ = _ := by simp [pow_two]; ring

private theorem rotated_mixed {f : ℂ → ℝ} (reg : ContDiffAt ℝ 2 f 0)
    (a : Axial) (r : ℝ) :
    let v := r • ((a.c:ℂ) + a.s * Complex.I)
    secondAt f 0 v (a.sign • (Complex.I * v)) = a.sign * r^2 *
      ((a.c^2 - a.s^2) * secondAt f 0 1 Complex.I -
       a.c * a.s * (secondAt f 0 1 1 - secondAt f 0 Complex.I Complex.I)) := by
  intro v
  let L := fderiv ℝ (fderiv ℝ f) 0
  have x : v = r • (a.c • (1:ℂ) + a.s • Complex.I) := by
    simp [v,Complex.real_smul]
  have y : Complex.I * v = r • (a.c • Complex.I - a.s • (1:ℂ)) := by
    rw [x,mul_smul_comm,mul_add,mul_smul_comm,mul_smul_comm,Complex.I_mul_I]
    simp [sub_eq_add_neg]
  have h : L Complex.I 1 = L 1 Complex.I := second_symm reg Complex.I 1
  change L v (a.sign • (Complex.I * v)) = a.sign * r^2 *
    ((a.c^2 - a.s^2) * L 1 Complex.I - a.c * a.s * (L 1 1 - L Complex.I Complex.I))
  rw [y,x]
  simp only [map_smul,map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,h]
  ring

theorem center_strain {p : StripPoint} (hp : p ∈ rect)
    {U : StripPoint → ℝ} {φ : StripPoint → ℂ} {f : ℂ → ℝ}
    (d : ContDiffAt ℝ 2 φ p) (z : φ p = 0) (reg : ContDiffAt ℝ 2 f 0)
    (h : U =ᶠ[𝓝 p] f ∘ φ) (a : Axial)
    (dx : fderiv ℝ φ p sx = ((Real.cos p.2)⁻¹ / 2 : ℝ) • ((a.c:ℂ) + a.s * Complex.I))
    (dy : fderiv ℝ φ p sy = a.sign • (Complex.I * fderiv ℝ φ p sx))
    (mixed : secondAt φ p sx sy = Real.tan p.2 • fderiv ℝ φ p sx) :
    ∃ b : ℝ, centerStrain f = localMatrix a b (orthogonalMixed U p) := by
  have l : ContDiffAt ℝ 2 f (φ p) := z.symm ▸ reg
  have m : mixedHessian U p = secondAt f 0 (fderiv ℝ φ p sx) (fderiv ℝ φ p sy) := by
    rw [mixedHessian,second_congr h,second_comp l d,h.fderiv_eq,
      fderiv_comp p (l.differentiableAt (by norm_num)) (d.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply,mixed,map_smul,smul_eq_mul,z]
    ring
  have eq : orthogonalMixed U p = a.sign *
      ((a.c^2 - a.s^2) * (centerStrain f).im - 2 * a.c * a.s * (centerStrain f).re) := by
    rw [orthogonalMixed,m,dy,dx,rotated_mixed reg a]
    have n := (cos_pos_rect hp).ne'
    simp only [centerStrain]
    field_simp
    ring
  rw [eq]
  exact rotate_entry a (centerStrain f).re (centerStrain f).im

#print axioms center_strain
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
