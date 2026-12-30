import EighteenFirstMatrix
import Mathlib.Algebra.BigOperators.Fin

/-! # Expansion of the first compression in basis coefficients

The six stored entries have cyclic order yz, zx, xy off the diagonal.
Symmetry supplies the other three entries before the two signs and
the three axes are combined. -/
namespace Bolza.First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

def Quad.ofEntries (m : Fin 3 → Fin 3 → ℝ) : Quad :=
  ⟨m 0 0,m 1 1,m 2 2,m 1 2,m 2 0,m 0 1⟩

def Triple.ofEntries (m : Fin 3 → Fin 3 → Fin 3 → ℝ) : Triple :=
  ⟨Quad.ofEntries (m 0),Quad.ofEntries (m 1),Quad.ofEntries (m 2)⟩

theorem Quad.eval_ofEntries (m : Fin 3 → Fin 3 → ℝ)
    (symm : ∀ j k, m j k = m k j) (u : V) :
    (Quad.ofEntries m).eval u = ∑ j, ∑ k, u j * u k * m j k := by
  simp only [eval,ofEntries,Fin.sum_univ_three]
  rw [symm 1 0, symm 2 1, symm 0 2]
  ring

theorem Compression.eval_sum {c : ℝ} (D : Compression c)
    (M : Bool → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (symm : ∀ s i j k, M s i j k = M s i k j)
    (hp : D.plus = Triple.ofEntries (M true))
    (hm : D.minus = Triple.ofEntries (M false)) (v w u : V) :
    D.eval v w u = ∑ i, ∑ j, ∑ k,
      ((v i * u j * u k) * M true i j k + (w i * u j * u k) * M false i j k) := by
  let m := fun j k => (∑ i, v i * M true i j k) + ∑ i, w i * M false i j k
  have mat : D.matrix v w = Quad.ofEntries m := by
    simp only [matrix,entry,hp,hm,Triple.sum,Triple.ofEntries,Quad.ofEntries,m,Fin.sum_univ_three]
  have sm : ∀ j k, m j k = m k j := by
    intro j k
    simp only [m,symm _ _ j k]
  rw [eval,mat,Quad.eval_ofEntries m sm]
  simp only [m,← Finset.sum_add_distrib,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms Quad.eval_ofEntries
#print axioms Compression.eval_sum
end
end Bolza.First
