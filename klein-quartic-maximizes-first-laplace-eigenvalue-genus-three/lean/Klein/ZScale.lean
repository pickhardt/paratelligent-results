import XChain
import MBRayleigh

/-! # The change in the Cartan connection under conformal rescaling
The extra term is expressed in the frame dual to the two coframe columns.
All identities are local so that they apply at a point on a seam as well. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal
open ComplexTest.Cartan
variable {a b p : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}

def scaled (u : ℂ → ℝ) (a : ℂ → ℂ) (z : ℂ) : ℂ := Real.exp (u z) • a z

def vx (a b : ℂ → ℂ) (z : ℂ) : ℂ :=
  ⟨(b z).im / wedge (a z) (b z), -(a z).im / wedge (a z) (b z)⟩

def vy (a b : ℂ → ℂ) (z : ℂ) : ℂ :=
  ⟨-(b z).re / wedge (a z) (b z), (a z).re / wedge (a z) (b z)⟩

def slope (u : ℂ → ℝ) (V : ℂ → ℂ) (z : ℂ) := fderiv ℝ u z (V z)
def spinTerm (u : ℂ → ℝ) (a b p : ℂ → ℂ) (z : ℂ) :=
  (p z).im * slope u (vx a b) z - (p z).re * slope u (vy a b) z

theorem on_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (h : DifferentiableAt ℝ f z) (v : ℂ) :
    HasDerivAt (f ∘ Cartan.path z v) (fderiv ℝ f z v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine z v) (by simp [Cartan.path])

theorem d_scaled (hu : DifferentiableAt ℝ u z) (ha : DifferentiableAt ℝ a z) (v : ℂ) :
    _root_.deriv (scaled u a ∘ Cartan.path z v) 0 = (Real.exp (u z) : ℂ) *
      (fderiv ℝ a z v + (fderiv ℝ u z v : ℂ) * a z) := by
  have d := ((on_line hu v).exp.smul (on_line ha v)).deriv
  unfold scaled
  convert d using 1
  simp only [Function.comp_apply,Cartan.path,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem resolve (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L Complex.I := by
  have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [e,map_add,map_smul,map_smul]
  rfl

theorem spin_law (hu : DifferentiableAt ℝ u z) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (j : wedge (a z) (b z) ≠ 0) (p : ℂ → ℂ) :
    conn (scaled u a) (scaled u b) (scaled u p) z =
      conn a b p z + spinTerm u a b p z := by
  have e : Cartan.exterior (scaled u a) (scaled u b) z =
      (Real.exp (u z) : ℂ) * (Cartan.exterior a b z +
        Complex.I * ((fderiv ℝ u z 1 : ℂ) * b z - (fderiv ℝ u z Complex.I : ℂ) * a z)) := by
    rw [Cartan.exterior,d_scaled hu hb,d_scaled hu ha,Cartan.exterior,(on_line hb 1).deriv,
      (on_line ha Complex.I).deriv]
    ring
  have r (v w : ℂ) : wedge (Real.exp (u z) • v) (Real.exp (u z) • w) =
      Real.exp (u z)^2 * wedge v w := by simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
  rw [conn,e,← Complex.real_smul,scaled,scaled,scaled,r,r,conn,spinTerm,slope,slope,
    resolve _ (vx a b z),resolve _ (vy a b z)]
  simp only [vx,vy,wedge,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  unfold wedge at j
  field_simp
  ring

#print axioms spin_law
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
