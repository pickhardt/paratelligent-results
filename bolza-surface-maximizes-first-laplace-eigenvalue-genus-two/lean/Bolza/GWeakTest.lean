import GSplitGraph

/-! # Testing by the closed domain

The two sides of a weak integral identity are continuous linear
functionals on the product of the two L² spaces. If they agree on the
smooth domain they agree on its graph closure.
-/
namespace Bolza.Green
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false

theorem gradientGraph_test {X : Type} [MeasurableSpace X]
    (μ : Measure X) (p : X → ℂ → X) (a : Lp ℂ 2 μ) (b : Lp ℝ 2 μ)
    (h : ∀ v ∈ smoothPairs μ p, ⟪a,v.2⟫_ℝ = ⟪b,v.1⟫_ℝ)
    (v : Lp ℝ 2 μ × Lp ℂ 2 μ) (m : v ∈ (gradientGraph μ p).space) :
    ⟪a,v.2⟫_ℝ = ⟪b,v.1⟫_ℝ := by
  have t : closure (smoothPairs μ p : Set _) ⊆
      {z : Lp ℝ 2 μ × Lp ℂ 2 μ | ⟪a,z.2⟫_ℝ = ⟪b,z.1⟫_ℝ} :=
    closure_minimal (fun z hz => h z hz)
      (isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst))
  exact t m

#print axioms gradientGraph_test
end
end Bolza.Green
