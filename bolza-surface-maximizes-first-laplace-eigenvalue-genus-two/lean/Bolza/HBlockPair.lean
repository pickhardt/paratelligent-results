import HContraction

/-! # Two contractions of the spectral blocks

The test function is real, so conjugating the integral transposes its
indices. The direct contraction is the squared trace norm and the
exchanged contraction is the sum of the squared entry norms. -/
namespace Bolza.Crossing
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def blockPair (C : Block2) (a b c d : Fin 2) : ℝ := (C a c * C b d).re

private theorem re_pair (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (P : JetPair μ) (g : X → ℝ)

theorem block_hermitian (a b : Fin 2) : conj (block P g a b) = block P g b a := by
  unfold block
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.star_def,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  rw [mul_comm (conj _)]

theorem block_direct :
    (∑ a, ∑ b, blockPair (block P g) a b a b) = traceSquare (block P g) := by
  rw [traceSquare,← re_pair,map_add,block_hermitian,block_hermitian]
  simp only [blockPair,Fin.sum_univ_two,add_mul,mul_add,Complex.add_re]
  rw [mul_comm (block P g 0 0) (block P g 1 1)]

theorem block_exchanged :
    (∑ a, ∑ b, blockPair (block P g) a b b a) = squareSum (block P g) := by
  unfold squareSum
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [blockPair,← block_hermitian P g a b,re_pair]

#print axioms block_direct
#print axioms block_exchanged
end
end Bolza.Crossing
