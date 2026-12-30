import HSBasis
import HBClass

/-! # Complex first variations

Use the eight-dimensional complex column as it stands. The real
parts of the diagonal entries and the squared Frobenius norm are
the same in every orthonormal basis for a Hermitian operator. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

abbrev I := Fin 8
abbrev V := EuclideanSpace ℂ I
abbrev Basis := OrthonormalBasis I ℂ V
abbrev Op := V →ₗ[ℂ] V
abbrev Mat := Matrix I I ℂ

def std : Basis := EuclideanSpace.basisFun _ _
def block (L : Column.CMat) : Mat := Matrix.of (fun i j : I => L i.val j.val)
def entry (T : Op) (i j : I) := ⟪std i,T (std j)⟫_ℂ

theorem matrix_entry (M : Mat) (i j : I) :
    entry M.toEuclideanLin i j = M i j := by
  unfold entry std
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,map_one,one_mul]
  change (M.mulVec (Pi.single j (1:ℂ))) i = _
  rw [Matrix.mulVec_single]
  simp

theorem tr (b : Basis) (T : Op) :
    ∑ i, (⟪b i,T (b i)⟫_ℂ).re = (LinearMap.trace ℂ V T).re := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply,Complex.re_sum]

theorem hs (b : Basis) {T : Op} (h : T.IsSymmetric) :
    (∑ j, ‖T (b j)‖^2) = (LinearMap.trace ℂ V (T.comp T)).re := by
  rw [← tr b]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.comp_apply,← h (b j)]
  simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜:=ℂ) (T (b j))).symm

def diag (b : Basis) (T : Op) (i : I) := (⟪b i,T (b i)⟫_ℂ).re

theorem diagonalize (L : Column.CMat) (h : (block L).IsHermitian) :
    ∃ b : Basis,
      (∑ i, diag b (block L).toEuclideanLin i) = ∑ i ∈ range 8, (L i i).re ∧
      (∑ i, (diag b (block L).toEuclideanLin i)^2) = Column.frob L ^ 2 := by
  let T := (block L).toEuclideanLin
  have a : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp h
  have n : Module.finrank ℂ V = 8 := by simp [V,I]
  let b := a.eigenvectorBasis n
  let x := a.eigenvalues n
  have eig (i : I) : T (b i) = (x i : ℂ) • b i := a.apply_eigenvectorBasis n i
  have d (i : I) : diag b T i = x i := by
    unfold diag
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.1 i]
    simp
  refine ⟨b,?_,?_⟩
  · rw [← Fin.sum_univ_eq_sum_range (fun i => (L i i).re)]
    unfold diag
    rw [tr,← tr std]
    exact sum_congr rfl (fun i _ => congrArg Complex.re (matrix_entry (block L) i i))
  · calc
      _ = ∑ i, ‖T (b i)‖^2 := by
        apply sum_congr rfl
        intro i _
        change diag b T i ^ 2 = _
        rw [d,eig,norm_smul,b.orthonormal.1 i,Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs]
      _ = ∑ j, ‖T (std j)‖^2 := (hs b a).trans (hs std a).symm
      _ = ∑ j : Fin 8, ∑ i : Fin 8, ‖L i.val j.val‖^2 := by
        apply sum_congr rfl
        intro j _
        rw [← std.sum_sq_norm_inner]
        exact sum_congr rfl (fun i _ => by rw [show ⟪std i,T (std j)⟫_ℂ = L i j from
          matrix_entry (block L) i j])
      _ = Column.frob L ^2 := by
        rw [sum_comm,Column.frob_sq,← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro i _
        exact Fin.sum_univ_eq_sum_range (fun j => ‖L i.val j‖^2) 8

#print axioms diagonalize
end
end Klein.Stability.ComplexTest
