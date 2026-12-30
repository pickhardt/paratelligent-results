import NOComplex
import Mathlib.MeasureTheory.Integral.Prod
/-! A diagonal harmonic norm depends only on the total seed mass
on a single triangle. The coefficient 56 is the ratio 336/6. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset MeasureTheory ComplexTest Symmetry
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} (a : Triangulation H μ ν g) {s : Bool}

attribute [local instance] Atlas.Chamber.measurable Atlas.Chamber.finite
theorem fiber_sum (r : Six actual s) (z : SixIndex → ℂ) (i : SixIndex) :
    (∑ k : Symmetry.G, ‖∑ j, r.R k j i • z j‖^2) = 56 * ∑ j, ‖z j‖^2 := by
  have q (k : Symmetry.G) :
      ‖∑ j, r.R k j i • z j‖^2 = ∑ j, ∑ l, r.R k j i*r.R k l i * ⟪z j,z l⟫ := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [real_inner_comm (z x) (z y)]
  simp only [q]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [← sum_mul,same]
  rw [← real_inner_self_eq_norm_sq]
  simp [delta]

variable [TopologicalSpace S] [CompactSpace S] [BorelSpace S]
theorem seed_norm (r : Six actual s) (v : SixIndex → a.chamber.T → ℂ)
    (cv : ∀ i, Continuous (a.develop r v i)) (i : SixIndex) :
    productL μ (a.develop r v i) (a.develop r v i) =
      56 * ∫ x, ∑ j, ‖v j x‖^2 ∂a.chamber.area := by
  let f : S → ℝ := fun x => ‖a.develop r v i x‖^2
  have h : Integrable f μ := ((cv i).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have q := ((a.chamber.split.symm).integrable_comp_emb a.chamber.cut.symm.measurableEmbedding).mpr h
  simp only [productL,real_inner_self_eq_norm_sq]
  rw [← (a.chamber.split.symm).integral_comp' f]
  change (∫ y, (f ∘ a.chamber.cut.symm) y ∂Measure.count.prod a.chamber.area) = _
  rw [integral_prod_symm _ q,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_count]
  simpa only [Function.comp_apply,f,develop,MeasurableEquiv.apply_symm_apply] using
    fiber_sum r (fun j => v j x) i

#print axioms seed_norm
end
end Klein.Stability.Tiles.Triangulation
