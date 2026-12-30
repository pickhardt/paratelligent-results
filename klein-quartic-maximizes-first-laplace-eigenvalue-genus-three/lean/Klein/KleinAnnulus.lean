import KleinRealization

/-! # The full collar in signed distance coordinates -/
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
open private count_matrix from KleinPatch
local instance : MeasurableSpace.CountablySeparated KleinCurve :=
  count_matrix {A : M | ∃ p, Cone p ∧ A = projector p}

def annulus := Set.Ioc 0 (mark 18) ×ˢ Set.Ioc (-0.98:ℝ) 0.98
def annMeasure := (fullRectangle (mark 18)).withDensity fullJac

theorem ann_meas : MeasurableSet annulus := measurableSet_Ioc.prod measurableSet_Ioc

instance annSigma : SigmaFinite annMeasure := by
  unfold annMeasure fullRectangle
  apply MeasureTheory.SigmaFinite.withDensity_of_ne_top'
  exact fun _ => ENNReal.ofReal_ne_top

theorem ann_supported : ∀ᵐ p ∂annMeasure, p ∈ annulus := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [fullRectangle,Measure.prod_restrict]
  exact ae_restrict_mem ann_meas

def flatChange (p : StripPoint) := (p.1, Real.arctan (Real.sinh p.2))
theorem flatChange_cont : Continuous flatChange :=
  continuous_fst.prodMk (Real.continuous_arctan.comp (Real.continuous_sinh.comp continuous_snd))

variable (u : UpperUniformization)
def annPoint := inCurve u ∘ flatChange
def annImage := annPoint u '' annulus
def annRegion := u.placeMap ⁻¹' annImage u
def annChart := choose u ∘ annPoint u

theorem ann_cont : Continuous (annPoint u) := (curve_cont u).comp flatChange_cont

theorem ann_inj : Set.InjOn (annPoint u) annulus :=
  (quartic_band u).mono (Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Icc_self)

theorem ann_image : MeasurableSet (annImage u) :=
  ann_meas.image_of_measurable_injOn (ann_cont u).measurable (ann_inj u)

theorem ann_region : MeasurableSet (annRegion u) :=
  u.measure.measurable (ann_image u)

theorem ann_chart : Measurable (annChart u) :=
  (choose_measurable u).comp (ann_cont u).measurable

theorem ann_emb : MeasurableEmbedding (fun x : annulus => annPoint u x) where
  injective := fun x y e => Subtype.ext (ann_inj u x.property y.property e)
  measurable := (ann_cont u).measurable.comp measurable_subtype_coe
  measurableSet_image' := by
    intro E h
    have e := (MeasurableEmbedding.subtype_coe ann_meas).measurableSet_image' h
    rw [show (fun x : annulus => annPoint u x) = annPoint u ∘ Subtype.val from rfl,
      Set.image_comp]
    exact e.image_of_measurable_injOn (ann_cont u).measurable
      ((ann_inj u).mono (by rintro _ ⟨x,_,rfl⟩; exact x.property))

#print axioms ann_emb

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
