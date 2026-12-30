import JMIndex
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace ComplexColumn
open Symmetry
open Klein.Column (group class8 CMat frob frob_sq)
open Klein.Column.Trial (backward inverseIndex signedPhase signedPhase_norm)


def shift (g : Klein.Column.G) : CMat →ₗ[ℝ] CMat where
  toFun A i j :=
    let t := backward g i j
    if i < 8 ∧ j < 8 then signedPhase true t.2.2 * A t.1 t.2.1 else 0
  map_add' := by
    intro A B
    funext i j
    simp only [Pi.add_apply]
    split <;> simp [mul_add]
  map_smul' := by
    intro c A
    funext i j
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp [Complex.real_smul,mul_left_comm]

def trace (A : CMat) := ∑ i ∈ range 8, (A i i).re
def pair (A B : CMat) := ∑ i ∈ range 8, ∑ j ∈ range 8, (A i j * conj (B i j)).re

theorem self (A : CMat) : pair A A = frob A ^ 2 := by
  simp only [pair,frob_sq,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem pair_symm (A B : CMat) : pair A B = pair B A := by
  simp only [pair,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,mul_comm]

variable {g : Klein.Column.G} (hg : g ∈ group)
include hg

theorem permute (f : ℕ → ℝ) :
    (∑ i ∈ range 8, f (inverseIndex g i)) = ∑ i ∈ range 8, f i :=
  sum_bij' (fun i _ => inverseIndex g i) (fun i _ => (g.perm i).1)
    (fun i h => mem_range.mpr (valid g hg i (mem_range.mp h)).1)
    (fun i h => mem_range.mpr (valid g hg i (mem_range.mp h)).2.2.1)
    (fun i h => (valid g hg i (mem_range.mp h)).2.1)
    (fun i h => (valid g hg i (mem_range.mp h)).2.2.2)
    (fun _ _ => rfl)

theorem sameNorm (A : CMat) : frob (shift g A) = frob A := by
  unfold frob
  congr 1
  rw [← permute hg (fun i => ∑ j ∈ range 8, ‖A i j‖^2)]
  apply sum_congr rfl
  intro i hi
  rw [← permute hg (fun j => ‖A (inverseIndex g i) j‖^2)]
  apply sum_congr rfl
  intro j hj
  simp [shift,mem_range.mp hi,mem_range.mp hj,norm_mul,signedPhase_norm,backward]

theorem samePair (A B : CMat) : pair (shift g A) (shift g B) = pair A B := by
  unfold pair
  rw [← permute hg (fun i => ∑ j ∈ range 8, (A i j * conj (B i j)).re)]
  apply sum_congr rfl
  intro i hi
  rw [← permute hg (fun j => (A (inverseIndex g i) j * conj (B (inverseIndex g i) j)).re)]
  apply sum_congr rfl
  intro j hj
  have h (z a b : ℂ) (hz : ‖z‖ = 1) : z*a*conj (z*b) = a * conj b := by
    rw [map_mul,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,if_pos (And.intro (mem_range.mp hi)
    (mem_range.mp hj)),h _ _ _ (signedPhase_norm _ _)]
  rfl

theorem sameTrace (A : CMat) : trace (shift g A) = trace A := by
  unfold trace
  rw [← permute hg (fun i => (A i i).re)]
  apply sum_congr rfl
  intro i hi
  have k (n : ℕ) : (n+3-n)%3 = 0 := by omega
  simp [shift,mem_range.mp hi,backward,k,signedPhase]

#print axioms samePair
end ComplexColumn
end
end Klein.Stability
