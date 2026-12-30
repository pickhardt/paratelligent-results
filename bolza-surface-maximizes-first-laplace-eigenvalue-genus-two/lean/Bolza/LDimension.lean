import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

/-! # Counting weak sections over the real numbers

Closure under a quarter turn makes the real kernel a complex subspace.
Any four independent complex vectors in this subspace yield an
orthonormal family there. Working with cardinal rank keeps the argument
valid before finite dimensionality has been established.
-/
namespace Bolza.WeakRank
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (H : Submodule ℝ E) (turn : ∀ u ∈ H, (-Complex.I) • u ∈ H)

include turn

theorem smul_mem (z : ℂ) {u : E} (hu : u ∈ H) : z • u ∈ H := by
  have hi : Complex.I • u ∈ H := by simpa only [neg_smul, neg_neg] using H.neg_mem (turn u hu)
  have e : z • u = z.re • u + z.im • (Complex.I • u) := by
    rw [← IsScalarTower.algebraMap_smul ℂ z.re, ← IsScalarTower.algebraMap_smul ℂ z.im, ← mul_smul, ← add_smul]
    exact congrArg (fun w : ℂ => w • u) (Complex.re_add_im z).symm
  rw [e]
  exact H.add_mem (H.smul_mem _ hu) (H.smul_mem _ hi)

theorem dimension
    (bound : ∀ v : Fin 4 → E, Orthonormal ℂ v → (∀ i, v i ∈ H) → False) :
    Module.rank ℝ H ≤ 6 := by
  let K : Submodule ℂ E :=
    { carrier := H
      zero_mem' := H.zero_mem
      add_mem' := H.add_mem
      smul_mem' := fun z _ hu => smul_mem H turn z hu }
  have dim : Module.rank ℂ K ≤ (↑(3 : ℕ) : Cardinal) := by
    by_contra! h
    have large : ↑(4 : ℕ) ≤ Module.rank ℂ K := by
      rw [show (4 : ℕ) = 3 + 1 by decide,Nat.cast_add_one,Cardinal.natCast_add_one_le_iff]
      exact h
    obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank large
    have hn := (gramSchmidt_orthonormal hv).comp_linearIsometry K.subtypeₗᵢ
    exact bound _ hn fun i => (gramSchmidtNormed ℂ v i).property
  have e : K.restrictScalars ℝ = H := by ext; rfl
  rw [← e]
  change Module.rank ℝ K ≤ 6
  rw [← rank_mul_rank ℝ ℂ K, Complex.rank_real_complex]
  exact (mul_le_mul_of_nonneg_left dim (zero_le (2 : Cardinal))).trans (by norm_num)

#print axioms smul_mem
#print axioms dimension
end
end Bolza.WeakRank
