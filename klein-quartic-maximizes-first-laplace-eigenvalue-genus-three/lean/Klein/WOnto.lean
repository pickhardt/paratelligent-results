import WCore
import VUniformization

/-! Pullback through the chamber quotient is onto on real L².
Closed sets on the cut surface agree almost everywhere with the
preimages of their compact images. This extends to the Borel
sigma-algebra and then to L² by density of simple functions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 37000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def alongCut (u : UpperUniformization) : RealL2 u.area →ₗᵢ[ℝ] Bulk :=
  Lp.compMeasurePreservingₗᵢ ℝ u.placeMap u.measure

theorem alongCut_ae (u : UpperUniformization) (f : RealL2 u.area) :
    ∀ᵐ x ∂μ, alongCut u f x = f (u.placeMap x) :=
  Lp.coeFn_compMeasurePreserving f u.measure

theorem cut_borel (u : UpperUniformization) {s : Set Faces} (hs : MeasurableSet s) :
    ∃ t : Set KleinCurve, MeasurableSet t ∧ ∀ᵐ x ∂μ, x ∈ s ↔ u.placeMap x ∈ t := by
  have h : MeasurableSet[MeasurableSpace.generateFrom {E : Set Faces | IsClosed E}] s := by
    rw [← borel_eq_generateFrom_isClosed,← BorelSpace.measurable_eq]
    exact hs
  refine MeasurableSpace.generateFrom_induction {E : Set Faces | IsClosed E}
    (fun E _ => ∃ t : Set KleinCurve, MeasurableSet t ∧ ∀ᵐ x ∂μ, x ∈ E ↔ u.placeMap x ∈ t)
    ?_ ?_ ?_ ?_ s h
  · intro E c _
    have k := (show IsClosed E from c).isCompact
    have d : Continuous u.placeMap := by
      change Continuous u.data.placePoint
      rw [← u.data.placed]
      exact point_cont _
    have m := (k.image d).measurableSet
    refine ⟨_,m,?_⟩
    have e := (u.measure.measure_preimage m.nullMeasurableSet).trans (u.compact_image E k)
    have r := ae_eq_of_subset_of_measure_ge (Set.subset_preimage_image u.placeMap E) e.le
      k.measurableSet.nullMeasurableSet (measure_ne_top _ _)
    exact r.mono fun _ h => Iff.of_eq h
  · exact ⟨∅,MeasurableSet.empty,Filter.Eventually.of_forall fun _ => Iff.rfl⟩
  · rintro E _ ⟨t,m,e⟩
    exact ⟨tᶜ,m.compl,e.mono fun _ h => not_congr h⟩
  · intro E _ a
    choose t m e using a
    refine ⟨⋃ n, t n,MeasurableSet.iUnion m,?_⟩
    filter_upwards [ae_all_iff.mpr e] with x hx
    simp only [Set.mem_iUnion,hx]

private theorem cut_indicator (u : UpperUniformization) (c : ℝ)
    {s : Set Faces} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∃ f : RealL2 u.area, alongCut u f = indicatorConstLp 2 hs hμs c := by
  obtain ⟨t,m,e⟩ := cut_borel u hs
  have ht : u.area t ≠ ⊤ := by
    rw [← u.measure.measure_preimage m.nullMeasurableSet]
    exact measure_ne_top _ _
  let f := indicatorConstLp 2 m ht c
  have h : ∀ᵐ y ∂u.area, f y = t.indicator (fun _ => c) y := indicatorConstLp_coeFn
  have k : ∀ᵐ x ∂μ, indicatorConstLp 2 hs hμs c x = s.indicator (fun _ => c) x :=
    indicatorConstLp_coeFn
  refine ⟨f,Lp.ext ?_⟩
  filter_upwards [alongCut_ae u f,u.measure.quasiMeasurePreserving.ae h,k,e] with x hx hy hz he
  rw [hx,hy,hz]
  by_cases a : x ∈ s
  · rw [Set.indicator_of_mem a,Set.indicator_of_mem (he.mp a)]
  · rw [Set.indicator_of_not_mem a,Set.indicator_of_not_mem (mt he.mpr a)]

theorem alongCut_surjective (u : UpperUniformization) : Function.Surjective (alongCut u) := by
  refine Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (fun z : Bulk => ∃ f : RealL2 u.area, alongCut u f = z) ?_ ?_ ?_
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact cut_indicator u c hs hμs.ne
  · rintro f g _ _ _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,by rw [map_add,hp,hq]⟩
  · exact (alongCut u).isometry.isClosedEmbedding.isClosed_range

#print axioms cut_borel
#print axioms alongCut_surjective
end
end Klein.Stability.Tiles.Triangulation.Standard
