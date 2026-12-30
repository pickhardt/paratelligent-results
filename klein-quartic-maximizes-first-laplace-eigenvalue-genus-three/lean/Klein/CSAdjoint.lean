import CSSmooth
import MBCoframe
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Reading the differential in a deformed orthonormal frame

The matrix of the coframe and its inverse are real symmetric. A derivative
from a centered disk includes a factor of two at the origin. Thus the tangent
map of the coordinate change is half the inverse coframe.
-/
namespace Klein.Hexagonal
open Stability ComplexTest InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

def components (L : ℂ →L[ℝ] ℝ) : ℂ :=
  ⟨L 1 / 2,L Complex.I / 2⟩

theorem read_linear (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = ⟪components L, 2 * z⟫ := by
  have d : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have e := congrArg L d
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  rw [←e,Complex.inner]
  simp [components]
  ring

theorem dual_symmetric (b : ℝ) (m v z : ℂ) :
    ⟪v,Coframe.dual b m z⟫ = ⟪Coframe.dual b m v,z⟫ := by
  simp only [Complex.inner,Coframe.dual,Complex.mul_re,Complex.div_ofReal_re,
    Complex.div_ofReal_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    shear,Complex.mul_im]
  ring

theorem norm_chain (L : ℂ →L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) (b : ℝ) (m : ℂ)
    (h : ∀ z, 2 * A z = Coframe.dual b m z) :
    ‖L.comp A‖ = ‖Coframe.dual b m (components L)‖ := by
  have t : L.comp A = toDualMap ℝ ℂ (Coframe.dual b m (components L)) := by
    ext z
    rw [ContinuousLinearMap.comp_apply,read_linear,h,dual_symmetric,toDualMap_apply]
  rw [t]
  exact (toDualMap ℝ ℂ).norm_map _

#print axioms norm_chain
end
end Klein.Hexagonal
