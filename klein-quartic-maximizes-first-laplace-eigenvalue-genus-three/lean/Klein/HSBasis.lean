import GSpectral
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace

/-! # An explicit orthonormal basis of traceless Hermitian triples

The diagonal directions are (1,-1,0)/√2 and (1,1,-2)/√6. Each
off-diagonal direction has two conjugate entries of modulus 1/√2.
We use the ordinary real Frobenius pairing, without a normalized trace.
-/
namespace Klein.KMP
open Moments Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000

abbrev T := U →ₗ[ℂ] U
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
def std : Basis3 := EuclideanSpace.basisFun _ _
def entry (A : T) (i j : Fin 3) := ⟪std i,A (std j)⟫_ℂ

theorem matrix_entry (M : Mat) (i j : Fin 3) :
    entry M.toEuclideanLin i j = M i j := by
  unfold entry std
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,map_one,one_mul]
  change (M.mulVec (Pi.single j (1:ℂ))) i = _
  rw [Matrix.mulVec_single]
  simp

theorem entries_ext {A B : T} (h : ∀ i j, entry A i j = entry B i j) : A = B := by
  obtain ⟨M,rfl⟩ := Matrix.toEuclideanLin.surjective A
  obtain ⟨N,rfl⟩ := Matrix.toEuclideanLin.surjective B
  simp only [matrix_entry] at h
  exact congrArg Matrix.toEuclideanLin (Matrix.ext h)

theorem trace_in (b : Basis3) (A : T) :
    ∑ i, RCLike.re ⟪b i,A (b i)⟫_ℂ = (LinearMap.trace ℂ U A).re := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply,Complex.re_sum,RCLike.re_to_complex]

def t := Real.sqrt 2 / 2
def s := Real.sqrt 6 / 6
theorem t_sq : t^2 = 1/2 := by rw [t,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
theorem s_sq : s^2 = 1/6 := by rw [s,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]; norm_num

def off (x y : ℝ) : ℂ := ⟨t*x,t*y⟩
def mat (v : V) : Mat :=
  !![↑(t * v 0 + s * v 1), off (v 2) (v 3), off (v 4) (v 5);
     conj (off (v 2) (v 3)), ↑(-t * v 0 + s * v 1), off (v 6) (v 7);
     conj (off (v 4) (v 5)), conj (off (v 6) (v 7)), ↑(-2 * s * v 1)]

def X (v : V) : T := (mat v).toEuclideanLin

theorem sym (v : V) : (X v).IsSymmetric := by
  apply Matrix.isHermitian_iff_isSymmetric.mp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,mat]

theorem traceless (b : Basis3) (v : V) :
    ∑ i, RCLike.re ⟪b i,X v (b i)⟫_ℂ = 0 := by
  rw [trace_in,← trace_in std]
  change ∑ i, RCLike.re (entry ((mat v).toEuclideanLin) i i) = 0
  simp [Fin.sum_univ_three,matrix_entry,mat]
  ring

end
end Klein.KMP
