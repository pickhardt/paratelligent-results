import CSSlope

/-!
# A variational invariant of a metric space

The Rayleigh quotient uses the two-dimensional Hausdorff measure and the
pointwise upper slope. Tests live on the entire metric space, including all
glued edges. Integrability is required for the function, its square and its
energy density. No spectral data enter the definition.
-/
namespace Klein.Hexagonal
open MeasureTheory Set
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

section Measures
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

structure Test (f : X → ℝ) : Prop where
  lip : ∃ K : ℝ≥0, LipschitzWith K f
  integrable : Integrable f μH[2]
  mass : Integrable (fun x => f x ^ 2) μH[2]
  energy : Integrable (fun x => slope f x ^ 2) μH[2]
  mean : ∫ x, f x ∂μH[2] = 0
  positive : 0 < ∫ x, f x ^ 2 ∂μH[2]

def rayleigh (f : X → ℝ) : ℝ :=
  (∫ x, slope f x ^ 2 ∂μH[2]) / (∫ x, f x ^ 2 ∂μH[2])

def candidates (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Set ℝ :=
  {r | ∃ f : X → ℝ, Test f ∧ r = rayleigh f}

theorem Test.comp {f : Y → ℝ} (h : Test f) (e : X ≃ᵢ Y) : Test (f ∘ e) := by
  have m := e.measurePreserving_hausdorffMeasure 2
  have b : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  obtain ⟨K,hK⟩ := h.lip
  refine ⟨⟨K*1,hK.comp e.isometry.lipschitz⟩, (m.integrable_comp_emb b).mpr h.integrable,
    (m.integrable_comp_emb b (g := fun y => f y ^ 2)).mpr h.mass, ?_, ?_, ?_⟩
  · simp only [slope_comp]
    exact (m.integrable_comp_emb b (g := fun y => slope f y ^ 2)).mpr h.energy
  · exact (m.integral_comp b f).trans h.mean
  · exact h.positive.trans_eq (m.integral_comp b (fun y => f y ^ 2)).symm

theorem rayleigh_comp (f : Y → ℝ) (e : X ≃ᵢ Y) : rayleigh (f ∘ e) = rayleigh f := by
  have m := e.measurePreserving_hausdorffMeasure 2
  have b : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  unfold rayleigh
  simp only [slope_comp,Function.comp_apply]
  exact congrArg₂ (· / ·) (m.integral_comp b (fun y => slope f y ^ 2))
    (m.integral_comp b (fun y => f y ^ 2))

theorem candidates_subset (e : X ≃ᵢ Y) : candidates Y ⊆ candidates X := by
  rintro _ ⟨f,h,rfl⟩
  exact ⟨f ∘ e,h.comp e,(rayleigh_comp f e).symm⟩

theorem candidates_nonneg {r : ℝ} (h : r ∈ candidates X) : 0 ≤ r := by
  obtain ⟨f,h,rfl⟩ := h
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) h.positive.le

end Measures

def first (X : Type) [MetricSpace X] : ℝ :=
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  sInf (candidates X)

theorem first_eq (e : X ≃ᵢ Y) : first X = first Y := by
  borelize X Y
  exact congrArg sInf (Subset.antisymm (candidates_subset e.symm) (candidates_subset e))

theorem first_nonneg (X : Type) [MetricSpace X] : 0 ≤ first X := by
  borelize X
  exact Real.sInf_nonneg (s := candidates X) (fun _ h => candidates_nonneg h)

section Borel
variable [m : MeasurableSpace X] [b : BorelSpace X]

theorem first_def : first X = sInf (candidates X) := by
  borelize X
  rfl

theorem Test.upper {f : X → ℝ} (h : Test f) : first X ≤ rayleigh f := by
  rw [first_def]
  exact csInf_le ⟨0,fun _ hr => candidates_nonneg hr⟩ ⟨f,h,rfl⟩

theorem has_test (h : 0 < first X) : ∃ f : X → ℝ, Test f := by
  by_contra! no
  have e : candidates X = ∅ := by
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨f,u,_⟩
    exact (no f u).elim
  rw [first_def,e,Real.sInf_empty] at h
  exact lt_irrefl _ h

theorem approximate (h : 0 < first X) {r : ℝ} (hr : first X < r) :
    ∃ f : X → ℝ, Test f ∧ rayleigh f < r := by
  obtain ⟨f,hf⟩ := has_test h
  rw [first_def] at hr
  obtain ⟨_,⟨g,t,rfl⟩,q⟩ := exists_lt_of_csInf_lt (s := candidates X) ⟨_,f,hf,rfl⟩ hr
  exact ⟨g,t,q⟩
end Borel

#print axioms first_eq
#print axioms approximate
end
end Klein.Hexagonal
