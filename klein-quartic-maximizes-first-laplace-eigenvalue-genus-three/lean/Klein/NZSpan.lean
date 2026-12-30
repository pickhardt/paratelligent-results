import NYOrthogonal

/-! The Gram identity gives twelve independent harmonic fields. Any space of
dimension at most twelve containing them therefore consists of their linear combinations. -/
namespace Klein.Stability.Tiles.Triangulation.Seed
open MeasureTheory Finset ComplexTest Symmetry
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21000

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g} (d : Seed a)

def fieldMap : Parts →ₗ[ℝ] (S → ℂ) where
  toFun := d.field
  map_add' := by
    intro x y
    funext q
    simp only [field, synth, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro r x
    funext q
    simp [field, synth, smul_add, smul_sum, mul_smul]

variable [CompactSpace S] [BorelSpace S]

theorem fieldMap_injective : Function.Injective d.fieldMap := by
  intro x y h
  have he : d.field (x - y) = 0 := (map_sub d.fieldMap x y).trans (sub_eq_zero.mpr h)
  have hz := d.pairing (x - y) (x - y)
  rw [he] at hz
  simp only [productL, Pi.zero_apply, inner_zero_left, integral_zero] at hz
  have nonneg (v : Symmetry.Vec Symmetry.V) : 0 ≤ dot v v :=
    sum_nonneg (fun _ _ => mul_self_nonneg _)
  apply sub_eq_zero.mp
  apply Prod.ext
  · exact funext (dot_zero (by linarith [nonneg (x - y).1, nonneg (x - y).2]))
  · exact funext (dot_zero (by linarith [nonneg (x - y).1, nonneg (x - y).2]))

theorem span (V : Submodule ℝ (S → ℂ)) [FiniteDimensional ℝ V]
    (dim : Module.finrank ℝ V ≤ 12) (includes : ∀ z, d.field z ∈ V)
    {u : S → ℂ} (hu : u ∈ V) : ∃ z, d.field z = u := by
  have le : LinearMap.range d.fieldMap ≤ V := by
    rintro _ ⟨z, rfl⟩
    exact includes z
  have eq : LinearMap.range d.fieldMap = V := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [LinearMap.finrank_range_of_inj d.fieldMap_injective]
    simpa [Parts, Symmetry.Vec, Symmetry.V, Module.finrank_prod] using dim
  rw [← eq] at hu
  exact hu

#print axioms span
end
end Klein.Stability.Tiles.Triangulation.Seed
