import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Logic.Equiv.Nat
import WSum

/-! # Isometric storage of scalar data

Use disjoint copies of a countable Hilbert basis to code two independent
vectors. The pairing preserves inner products separately on each copy. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def encodeTo (b : HilbertBasis ℕ ℝ H) (c : HilbertBasis ℕ ℝ K) : K ≃ₗᵢ[ℝ] H :=
  c.repr.trans b.repr.symm

variable (b : HilbertBasis ℕ ℝ H)

private def twoRows : ℕ ⊕ ℕ → WithLp 2 (H × H)
  | .inl i => (WithLp.equiv 2 _).symm (b i,0)
  | .inr i => (WithLp.equiv 2 _).symm (0,b i)

private theorem twoRows_orthonormal :
    Orthonormal ℝ (twoRows b ∘ Equiv.natSumNatEquivNat.symm) := by
  have h : Orthonormal ℝ (twoRows b) := by
    rw [orthonormal_iff_ite]
    rintro (i|i) (j|j) <;> simp [twoRows,orthonormal_iff_ite.mp b.orthonormal]
  exact h.comp _ Equiv.natSumNatEquivNat.symm.injective

private theorem detect (x : H) (h : ∀ i, ⟪b i,x⟫ = 0) : x = 0 := by
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact (b.repr_apply_apply x i).trans (h i)

private theorem twoRows_complete :
    (Submodule.span ℝ (Set.range (twoRows b ∘ Equiv.natSumNatEquivNat.symm))).orthogonal = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have zero (i : ℕ ⊕ ℕ) : ⟪twoRows b i,x⟫ = 0 := by
    apply (Submodule.mem_orthogonal _ _).mp hx
    exact Submodule.subset_span ⟨Equiv.natSumNatEquivNat i,
      congrArg (twoRows b) (Equiv.natSumNatEquivNat.symm_apply_apply i)⟩
  have f : x.fst = 0 := detect b _ (fun i => by simpa [twoRows] using zero (.inl i))
  have g : x.snd = 0 := detect b _ (fun i => by simpa [twoRows] using zero (.inr i))
  change x = 0
  exact (WithLp.equiv 2 _).injective (Prod.ext f g)

def pairCode : WithLp 2 (H × H) ≃ₗᵢ[ℝ] H := by
  letI : CompleteSpace H := b.repr.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  exact encodeTo b (HilbertBasis.mkOfOrthogonalEqBot (twoRows_orthonormal b) (twoRows_complete b))

def couple (x y : H) : H := pairCode b ((WithLp.equiv 2 _).symm (x,y))

theorem couple_norm (x y : H) : ‖couple b x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [couple,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem couple_inner (x y u v : H) :
    ⟪couple b x y,couple b u v⟫ = ⟪x,u⟫ + ⟪y,v⟫ := by
  rw [couple,couple,LinearIsometryEquiv.inner_map_map]
  rfl

def double {E : Type} [AddCommMonoid E] [Module ℝ E] (f g : E →ₗ[ℝ] H) : E →ₗ[ℝ] H :=
  (pairCode b).toLinearEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (H × H)).symm.toLinearMap.comp (f.prod g))

theorem double_apply {E : Type} [AddCommMonoid E] [Module ℝ E] (f g : E →ₗ[ℝ] H) (x : E) :
    double b f g x = couple b (f x) (g x) := rfl

#print axioms pairCode
#print axioms couple_norm
#print axioms couple_inner
#print axioms double_apply
end
end Klein.Stability.Tiles.Triangulation.Standard
