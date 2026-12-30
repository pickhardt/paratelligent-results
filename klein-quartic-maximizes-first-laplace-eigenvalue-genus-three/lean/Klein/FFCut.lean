import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Area growth for a geodesic tube stopped at the first cut
The normal directions carry arclength on the two copies of the core.
Different directions can have different cut times, including zero.
No estimate on those times or on the number of sheets is assumed.
-/
namespace Klein.Sys
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The integral formula for the volume of closed sublevel sets.
A is specified only for nonnegative radii. -/
structure CutFormula (A : ℝ → ℝ) (ℓ : ℝ) : Prop where
  data : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (c : Ω → ℝ), ν.real univ = 2*ℓ ∧ Measurable c ∧ (∀ u, 0 ≤ c u) ∧
        ∀ t : ℝ, 0 ≤ t → A t = ∫ u, sinh (min t (c u)) ∂ν

namespace CutFormula
variable {A : ℝ → ℝ} {ℓ : ℝ}

theorem integrable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {c : Ω → ℝ} (hc : Measurable c) (pos : ∀ u, 0 ≤ c u) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u => sinh (min t (c u))) ν := by
  exact Integrable.of_mem_Icc 0 (sinh t)
    (continuous_sinh.measurable.comp (measurable_const.min hc)).aemeasurable
    (Eventually.of_forall fun u => ⟨sinh_nonneg_iff.mpr (le_min ht (pos u)),
      sinh_le_sinh.mpr (min_le_left _ _)⟩)

theorem zero (h : CutFormula A ℓ) : A 0 = 0 := by
  obtain ⟨Ω,m,ν,fin,c,_,_,p,e⟩ := h.data
  rw [e 0 le_rfl]
  simp [min_eq_left, p]

theorem mono (h : CutFormula A ℓ) : MonotoneOn A (Ici 0) := by
  obtain ⟨Ω,m,ν,fin,c,_,hc,p,e⟩ := h.data
  intro s hs t ht st
  rw [e _ hs,e _ ht]
  exact integral_mono (integrable ν hc p hs) (integrable ν hc p ht)
    (fun u => sinh_le_sinh.mpr (min_le_min_right _ st))

theorem nonneg (h : CutFormula A ℓ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ A t :=
  h.zero ▸ h.mono (left_mem_Ici) ht ht

theorem upper (h : CutFormula A ℓ) (t : ℝ) (ht : 0 ≤ t) : A t ≤ 2*ℓ * sinh t := by
  obtain ⟨Ω,m,ν,fin,c,mass,hc,p,e⟩ := h.data
  rw [e _ ht,←mass,←smul_eq_mul,←integral_const]
  exact integral_mono (integrable ν hc p ht) (integrable_const _)
    (fun u => sinh_le_sinh.mpr (min_le_left _ _))

theorem ratio (h : CutFormula A ℓ) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    A t * sinh s ≤ A s * sinh t := by
  obtain ⟨Ω,m,ν,fin,c,_,hc,p,e⟩ := h.data
  have ht := hs.le.trans hst
  rw [e _ ht,e _ hs.le,←integral_mul_const,←integral_mul_const]
  apply integral_mono ((integrable ν hc p ht).mul_const _) ((integrable ν hc p hs.le).mul_const _)
  intro u
  change sinh (min t (c u)) * sinh s ≤ sinh (min s (c u)) * sinh t
  rcases le_total (c u) s with k|k
  · rw [min_eq_right k,min_eq_right (k.trans hst)]
    exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr hst) (sinh_nonneg_iff.mpr (p u))
  · rw [min_eq_left k,mul_comm (sinh s)]
    exact mul_le_mul_of_nonneg_right (sinh_le_sinh.mpr (min_le_left _ _)) (sinh_nonneg_iff.mpr hs.le)

#print axioms upper
#print axioms ratio
end CutFormula
end
end Klein.Sys
