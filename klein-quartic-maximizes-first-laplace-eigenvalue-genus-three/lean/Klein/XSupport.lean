import XArcs
import XEdgeRep
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

theorem dy_full : Measure.IsOpenPosMeasure dy := by
  constructor
  intro E o m
  obtain ⟨U,oU,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨z,hz⟩ := m
  have h : z.val ∈ closure (Set.Ioo (-1:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact z.property
  have a := mem_closure_iff.mp h U oU hz
  rw [dy,comap_subtype_coe_apply (show MeasurableSet Atlas.interval from measurableSet_Icc)]
  refine ne_of_gt (lt_of_lt_of_le ((oU.inter isOpen_Ioo).measure_pos volume a) (measure_mono ?_))
  exact fun t ht => ⟨⟨t,Set.Ioo_subset_Icc_self ht.2⟩,ht.1,rfl⟩

theorem sides_full : Measure.IsOpenPosMeasure ν := by
  letI := dy_full
  letI : Measure.IsOpenPosMeasure (Measure.count : Measure Atlas.Bank) := by
    constructor
    rintro E _ ⟨x,h⟩
    exact ne_of_gt (lt_of_lt_of_le (by rw [Measure.count_singleton];exact zero_lt_one)
      (measure_mono (Set.singleton_subset_iff.mpr h)))
  constructor
  intro E o h
  apply ne_of_gt
  rw [ν,withDensity_apply _ o.measurableSet,setLIntegral_pos_iff
    sideWeight_cont.measurable.ennreal_ofReal]
  refine lt_of_lt_of_le (o.measure_pos _ h) (measure_mono ?_)
  exact fun p hp => ⟨(ENNReal.ofReal_pos.mpr (sideWeight_pos p)).ne',hp⟩

#print axioms sides_full
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
