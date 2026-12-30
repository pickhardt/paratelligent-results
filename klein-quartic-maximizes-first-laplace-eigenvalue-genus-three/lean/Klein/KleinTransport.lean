import KleinAnnulus

/-! # From area of compact patches to the full annulus identity -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open ComplexTest
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}
variable (u : UpperUniformization)

theorem ann_transport
    (pres : ∀ K : Set StripPoint, IsCompact K → K ⊆ annulus →
      u.area (annPoint u '' K) = annMeasure K) :
    Measure.map (annPoint u) annMeasure = u.area.restrict (annImage u) := by
  let v : annulus → StripPoint := Subtype.val
  let f := annPoint u ∘ v
  have i : MeasurableEmbedding f := ann_emb u
  have m : Measurable v := measurable_subtype_coe
  let d := Measure.comap f u.area
  let ν := Measure.map v d
  haveI : IsFiniteMeasure u.area := u.data.finite
  haveI : IsFiniteMeasure d := by
    constructor
    unfold d
    rw [i.comap_apply]
    exact measure_lt_top _ _
  have test (E : Set StripPoint) (h : MeasurableSet E) :
      ν E = u.area (annPoint u '' (E ∩ annulus)) := by
    unfold ν d
    rw [Measure.map_apply m h,i.comap_apply,show f = annPoint u ∘ v from rfl,
      Set.image_comp,Set.image_preimage_eq_inter_range,show Set.range v = annulus from Subtype.range_coe]
  have eq : ν = annMeasure := by
    apply Measure.ext
    intro E h
    have p : ν E = ν (E ∩ annulus) := by
      rw [test E h,test _ (h.inter ann_meas),Set.inter_assoc,Set.inter_self]
    have q : annMeasure E = annMeasure (E ∩ annulus) := by
      apply measure_congr
      filter_upwards [ann_supported] with x hx
      exact propext ⟨fun a => ⟨a,hx⟩,fun a => a.1⟩
    rw [p,q,(h.inter ann_meas).measure_eq_iSup_isCompact ν,
      (h.inter ann_meas).measure_eq_iSup_isCompact annMeasure]
    refine iSup_congr fun K => iSup_congr fun sub => iSup_congr fun c => ?_
    have b := sub.trans Set.inter_subset_right
    rw [test _ c.measurableSet,Set.inter_eq_self_of_subset_left b]
    exact pres K c b
  rw [←eq,show ν = Measure.map v d from rfl,Measure.map_map (ann_cont u).measurable m]
  change Measure.map f (Measure.comap f u.area) = _
  rw [i.map_comap,show f = annPoint u ∘ v from rfl,Set.range_comp,
    show Set.range v = annulus from Subtype.range_coe]
  rfl

theorem ann_pull (p : Measure.map (annPoint u) annMeasure = u.area.restrict (annImage u)) :
    Measure.map (annChart u) annMeasure = μ.restrict (annRegion u) := by
  rw [annChart,←Measure.map_map (choose_measurable u) (ann_cont u).measurable,p,
    ←(u.measure.restrict_preimage (ann_image u)).map_eq,
    Measure.map_map (choose_measurable u) u.measure.measurable]
  apply Eq.trans _ (Measure.map_id (μ := μ.restrict (annRegion u)))
  exact Measure.map_congr (ae_restrict_of_ae (ae_left u))

#print axioms ann_transport
#print axioms ann_pull
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
