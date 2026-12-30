import PeriodHodgeClass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Matrix.Notation

/-! Symmetric two-by-two complex matrices with Frobenius norm. Storing
the common off-diagonal value b as (1+i)b accounts for both occurrences
with no choice of a square root. -/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 1800000

abbrev Symmetric := EuclideanSpace ℂ (Fin 3)

theorem dimension : Module.finrank ℝ Symmetric = 6 := by
  have c : Module.finrank ℝ ℂ = 2 := by rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ Symmetric, c,
    finrank_euclideanSpace_fin]

namespace Symmetric

def wt : ℂ := 1 + Complex.I

theorem wt_sq : ‖wt‖^2 = 2 := by
  norm_num [Complex.sq_norm,Complex.normSq_apply,wt]

theorem wt_ne : wt ≠ 0 := by
  intro h
  have k := wt_sq
  rw [h,norm_zero] at k
  norm_num at k

/-- Read the indicated column in the conjugate basis. -/
def read (i : Fin 2) : Symmetric →ₗ[ℝ] Pair where
  toFun y j := if i = j then (if i = 0 then y 0 else y 2) else wt⁻¹ * y 1
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,PiLp.add_apply]
    split
    · split <;> rfl
    · rw [mul_add]
  map_smul' r x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,PiLp.smul_apply]
    split
    · split <;> rfl
    · rw [mul_smul_comm]

/-- For symmetric inputs it suffices to store the first column and
the lower right entry. -/
def store : (Fin 2 → Pair) →ₗ[ℝ] Symmetric where
  toFun A := (WithLp.equiv 2 _).symm ![A 0 0, wt * A 0 1, A 1 1]
  map_add' A B := by
    apply PiLp.ext
    intro j
    fin_cases j
    · rfl
    · exact mul_add wt _ _
    · rfl
  map_smul' r A := by
    apply PiLp.ext
    intro j
    fin_cases j
    · rfl
    · exact mul_smul_comm r wt _
    · rfl

theorem frob (y : Symmetric) :
    ‖y‖^2 = (‖read 0 y 0‖^2 + ‖read 0 y 1‖^2) + (‖read 1 y 0‖^2 + ‖read 1 y 1‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  change ‖y 0‖^2 + ‖y 1‖^2 + ‖y 2‖^2 =
    (‖y 0‖^2 + ‖wt⁻¹ * y 1‖^2) + (‖wt⁻¹ * y 1‖^2 + ‖y 2‖^2)
  rw [norm_mul,mul_pow,norm_inv,inv_pow,wt_sq]
  ring

theorem restore (A : Fin 2 → Pair) (h : ∀ i j, A j i = A i j) (i : Fin 2) :
    read i (store A) = A i := by
  funext j
  fin_cases i <;> fin_cases j
  · rfl
  · exact inv_mul_cancel_left₀ wt_ne _
  · exact (inv_mul_cancel_left₀ wt_ne (A 0 1)).trans (h 1 0)
  · rfl

#print axioms dimension
#print axioms frob
#print axioms restore
end Symmetric
end
end Bolza.PeriodHodge
