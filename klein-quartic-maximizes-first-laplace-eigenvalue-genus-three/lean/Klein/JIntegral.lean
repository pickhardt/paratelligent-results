import JStress

/-! # From the unrotated entries to two real Rayleigh tests -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ]

namespace Tensor
variable (u : Tensor μ)

def Rows (L : Column.CMat) : Prop :=
  ∀ i j : I, L i.val j.val = ∫ x, polar (u.m x) (u.p x i) (u.q x i)
    (u.p x j) (u.q x j) ∂μ

def r (z : V) (x : S) := realGrad ⟪z,u.p x⟫_ℂ ⟪z,u.q x⟫_ℂ
def s (z : V) (x : S) := imagGrad ⟪z,u.p x⟫_ℂ ⟪z,u.q x⟫_ℂ

omit [CompactSpace S] [T2Space S] [BorelSpace S] [IsFiniteMeasure μ] in
theorem coord (i : I) (p : V) : ⟪std i,p⟫_ℂ = p i := by
  rw [std,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]

theorem op_eq {L : Column.CMat} (h : u.Rows L) : (block L).toEuclideanLin = u.op := by
  obtain ⟨M,e⟩ := Matrix.toEuclideanLin.surjective u.op
  have a : block L = M := by
    ext i j : 1
    rw [← matrix_entry M,e,entry,u.form]
    simp only [coord]
    exact h i j
  rw [a,e]

theorem diagonal (z : V) (ir : Integrable (fun x => linear (u.m x) (u.r z x)) μ)
    (is : Integrable (fun x => linear (u.m x) (u.s z x)) μ) :
    (⟪z,u.op z⟫_ℂ).re = stress μ u.m (u.r z) + stress μ u.m (u.s z) := by
  have a := (innerSL ℂ z).integral_comp_comm (u.integrable z)
  change (∫ x, ⟪z,u.slice z x⟫_ℂ ∂μ) = ⟪z,u.op z⟫_ℂ at a
  have h : Integrable (fun x => ⟪z,u.slice z x⟫_ℂ) μ :=
    (innerSL ℂ z).integrable_comp (u.integrable z)
  rw [← a,stress,stress,← integral_add ir is]
  have v := integral_re h
  simp only [RCLike.re_to_complex] at v
  rw [← v]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change (⟪z,u.slice z x⟫_ℂ).re = _
    rw [slice,paired]
    exact split_point _ _ _)

theorem basis {L : Column.CMat} (h : u.Rows L) :
    ∃ b : Basis, (∑ i, diag b u.op i) = ∑ i ∈ range 8, (L i i).re ∧
      (∑ i, (diag b u.op i)^2) = Column.frob L ^ 2 := by
  have herm := Matrix.isHermitian_iff_isSymmetric.mpr
    (show (block L).toEuclideanLin.IsSymmetric by rw [u.op_eq h];exact u.symm)
  rw [← u.op_eq h]
  exact diagonalize L herm

#print axioms basis
#print axioms diagonal
end Tensor
end
end Klein.Stability.ComplexTest
