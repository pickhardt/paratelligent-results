import TwentyRaw
import TwentyRawMeas
import NineteenActionMeas

/-! # Measurable test fields from a triangle program

Extend each transformed program by zero off its chart and add the extensions.
The value on an overlap is immaterial. The measure-preserving charts pull all
other tiles back to null sets, so the prescribed formulas hold almost everywhere
on each copy of the reference triangle. -/

namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000
attribute [local instance] Model.meas Model.finite
variable {m : Model} {d : ℕ}

theorem transform_meas (M : Mat d) (hM : ∀ i, Measurable (M i))
    (w : List (Fin 3)) : Measurable (transform M w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact (hM i).comp ih

private theorem ae_T : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, z ∈ Triangle.T := by
  rw [← Triangle.image, Triangle.valid.image]
  apply (ae_withDensity_iff Triangle.weight_meas).mpr
  filter_upwards [ae_restrict_mem (Triangle.triangle_meas Triangle.P Triangle.Q)] with z hz
  exact fun _ => hz

private theorem avoid (g : TriangleCover m Triangle.P Triangle.Q) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ l, l ≠ k → g.chart k z ∉ g.tile l := by
  apply ae_all_iff.mpr
  intro l
  by_cases h : l = k
  · exact Filter.Eventually.of_forall fun _ ne => False.elim (ne h)
  have no : ∀ᵐ x ∂m.μ.restrict (g.tile k), x ∉ g.tile l := by
    rw [ae_iff, Measure.restrict_apply₀' (g.measurable k)]
    simp only [not_not,setOf_mem_eq]
    exact g.overlap h
  rw [← (g.maps k).map_eq] at no
  filter_upwards [ae_of_ae_map (g.maps k).measurable.aemeasurable no] with z hz
  exact fun _ => hz

theorem paint (g : TriangleCover m Triangle.P Triangle.Q)
    (emb : ∀ k, MeasurableEmbedding (fun z : Triangle.T => g.chart k z))
    (sub : ∀ k, g.chart k '' Triangle.T ⊆ g.tile k)
    (word : Fin 96 → List (Fin 3)) (M : Mat d) (hM : ∀ i, Measurable (M i))
    (code : ℝ → ℝ → Fin d → ℝ) (hc : Measurable (fun z : Triangle.Plane => code z.1 z.2)) :
    ∃ u : Fin d → m.X → ℝ, (∀ i, Measurable (u i)) ∧
      ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ j,
      u j (g.chart k z) =
        transform M (word k) (code (Triangle.unparam z).1 (Triangle.unparam z).2) j := by
  let value (k : Fin 96) (i : Fin d) (z : Triangle.T) :=
    transform M (word k) (code (Triangle.unparam z).1 (Triangle.unparam z).2) i
  have mv (k : Fin 96) (i : Fin d) : Measurable (value k i) :=
    (measurable_pi_apply i).comp ((transform_meas M hM (word k)).comp
      (hc.comp (Triangle.unparam_meas.comp measurable_subtype_coe)))
  let patch (k : Fin 96) (i : Fin d) :=
    Function.extend (fun z : Triangle.T => g.chart k z) (value k i) (fun _ => (0:ℝ))
  have mp (k : Fin 96) (i : Fin d) : Measurable (patch k i) :=
    (emb k).measurable_extend (mv k i) measurable_const
  refine ⟨fun i x => ∑ k, patch k i x,fun i => Finset.measurable_sum _ (fun k _ => mp k i),?_⟩
  intro k
  filter_upwards [ae_T,avoid g k] with z hz ha
  intro i
  rw [Finset.sum_eq_single k]
  · exact (emb k).injective.extend_apply (value k i) (fun _ => 0) ⟨z,hz⟩
  · intro l _ hl
    apply Function.extend_apply'
    rintro ⟨y,e⟩
    exact ha l hl (sub l ⟨y,y.property,e⟩)
  · simp

#print axioms paint
end
end Bolza.Quasi.Mirrors
