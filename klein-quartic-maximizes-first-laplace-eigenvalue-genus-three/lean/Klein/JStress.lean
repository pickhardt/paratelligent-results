import JDiagonal
import HLTest

/-! # The complex stress integral in a fixed orthonormal coframe

For an eight-component field the two entries of its differential
are vectors in V. The harmonic coefficient acts on the coframe by
the traceless symmetric matrix with rows (a,b) and (b,-a). -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

def kernel (m : ℂ) (p q z : V) : V :=
  ((-2:ℂ)*(m.re * ⟪p,z⟫_ℂ + m.im * ⟪q,z⟫_ℂ)) • p +
  ((-2:ℂ)*(m.im * ⟪p,z⟫_ℂ - m.re * ⟪q,z⟫_ℂ)) • q

def polar (m a b c d : ℂ) : ℂ :=
  -2*(m.re*(a*conj c-b*conj d)+m.im*(a*conj d+b*conj c))

theorem paired (m : ℂ) (p q z w : V) :
    ⟪w,kernel m p q z⟫_ℂ =
      polar m ⟪w,p⟫_ℂ ⟪w,q⟫_ℂ ⟪z,p⟫_ℂ ⟪z,q⟫_ℂ := by
  simp only [kernel,polar,inner_add_right,inner_smul_right,inner_conj_symm]
  ring

def realGrad (p q : ℂ) : ℂ := ⟨p.re,q.re⟩
def imagGrad (p q : ℂ) : ℂ := ⟨p.im,q.im⟩

theorem split_point (m p q : ℂ) :
    (polar m p q p q).re =
      linear m (realGrad p q) + linear m (imagGrad p q) := by
  simp only [linear,shear,real_inner_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex,
    RCLike.inner_apply,polar,realGrad,imagGrad,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,Complex.re_ofNat,
    Complex.im_ofNat]
  ring

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ]

structure Tensor (μ : Measure S) where
  m : S → ℂ
  p : S → V
  q : S → V
  cm : Continuous m
  cp : Continuous p
  cq : Continuous q

namespace Tensor
variable (u : Tensor μ)

def slice (z : V) (x : S) := kernel (u.m x) (u.p x) (u.q x) z

theorem integrable (z : V) : Integrable (u.slice z) μ := by
  apply compactInt
  have p : Continuous (fun x => ⟪u.p x,z⟫_ℂ) := u.cp.inner continuous_const
  have q : Continuous (fun x => ⟪u.q x,z⟫_ℂ) := u.cq.inner continuous_const
  have a := Complex.continuous_ofReal.comp (Complex.continuous_re.comp u.cm)
  have b := Complex.continuous_ofReal.comp (Complex.continuous_im.comp u.cm)
  exact ((continuous_const.mul ((a.mul p).add (b.mul q))).smul u.cp).add
    ((continuous_const.mul ((b.mul p).sub (a.mul q))).smul u.cq)

def op : Op where
  toFun z := ∫ x, u.slice z x ∂μ
  map_add' z w := by
    rw [← integral_add (u.integrable z) (u.integrable w)]
    congr 1
    funext x
    simp only [slice,kernel,inner_add_right,mul_add,sub_eq_add_neg,neg_add,add_smul]
    abel
  map_smul' c z := by
    rw [RingHom.id_apply,← integral_smul]
    congr 1
    funext x
    simp only [slice,kernel,inner_smul_right,smul_add,smul_smul]
    congr 2 <;> ring

theorem form (z w : V) : ⟪w,u.op z⟫_ℂ =
    ∫ x, polar (u.m x) ⟪w,u.p x⟫_ℂ ⟪w,u.q x⟫_ℂ ⟪z,u.p x⟫_ℂ ⟪z,u.q x⟫_ℂ ∂μ := by
  have a : (∫ x, ⟪w,u.slice z x⟫_ℂ ∂μ) = ⟪w,u.op z⟫_ℂ :=
    (innerSL ℂ w).integral_comp_comm (u.integrable z)
  rw [← a]
  simp only [slice,paired]

theorem symm : u.op.IsSymmetric := by
  intro z w
  rw [← inner_conj_symm,u.form,u.form,← integral_conj]
  congr 1
  funext x
  simp only [polar,map_mul,map_add,map_neg,map_sub,starRingEnd_self_apply,Complex.conj_ofReal,
    map_ofNat]
  ring

#print axioms symm
end Tensor
end
end Klein.Stability.ComplexTest
