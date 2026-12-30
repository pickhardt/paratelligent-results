import VIdentify

/-! # Area on the glued surface

For compact subsets of the curve, compactness of the full preimage turns
the chamber bound into a lower bound on the pushforward measure. Inner
regularity and the total area give equality. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

attribute [local instance] EdgeModel.finite

variable (u : EdgeModel)

theorem surface_preserving : MeasurePreserving (surfacePoint u) μ u.area := by
  letI : CompactSpace KleinCurve := by
    constructor
    rw [←Set.range_eq_univ.mpr (onto u)]
    exact isCompact_range (point_cont u)
  have m := (point_cont u).measurable
  have lower (E : Set KleinCurve) (h : MeasurableSet E) :
      u.area E ≤ μ (surfacePoint u ⁻¹' E) := by
    rw [h.measure_eq_iSup_isCompact u.area]
    refine iSup_le fun K => iSup_le fun s => iSup_le fun c => ?_
    have b := bound u _ (c.isClosed.preimage (point_cont u)).isCompact
    rw [Set.image_preimage_eq _ (onto u)] at b
    exact b.trans (measure_mono (Set.preimage_mono s))
  refine ⟨m,Measure.ext fun E h => ?_⟩
  rw [Measure.map_apply m h]
  refine le_antisymm ?_ (lower E h)
  apply ENNReal.le_of_add_le_add_right (measure_ne_top u.area Eᶜ)
  calc
    _ ≤ μ (surfacePoint u ⁻¹' E) + μ (surfacePoint u ⁻¹' Eᶜ) :=
      add_le_add le_rfl (lower Eᶜ h.compl)
    _ = μ Set.univ := by rw [Set.preimage_compl,measure_add_measure_compl (m h)]
    _ = u.area Set.univ :=
      (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (mass.trans u.mass.symm)
    _ = _ := (measure_add_measure_compl h).symm

theorem image_area (E : Set Faces) (c : IsCompact E) :
    u.area (surfacePoint u '' E) = μ E := by
  refine le_antisymm (bound u E c) ?_
  have p := surface_preserving u
  rw [← p.map_eq,Measure.map_apply p.measurable (c.image (point_cont u)).measurableSet]
  exact measure_mono (Set.subset_preimage_image _ _)

#print axioms surface_preserving
#print axioms image_area
end
end Klein.Stability.Tiles.Triangulation.Standard
