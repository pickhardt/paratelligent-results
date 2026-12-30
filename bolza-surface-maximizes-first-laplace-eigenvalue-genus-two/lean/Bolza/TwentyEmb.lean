import NineteenMeasure

/-! # Measurable embeddings of the reference triangle

The closed disk is embedded by the systole estimate. Shrink its
domain to the reference triangle, then postcompose with any mirror
word to cover the corresponding tile. -/
namespace Bolza.Quasi.Surface
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
attribute [local instance] Model.meas

private def patchPoint (z : Triangle.T) : PeriodDisk.patch :=
  ⟨Triangle.cpx z,Triangle.inside ⟨z,z.property,rfl⟩⟩

private theorem patchEmb : MeasurableEmbedding patchPoint := by
  have e := Triangle.cpx.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe Triangle.measurable_T)
  refine ⟨fun z w h => e.injective (congrArg Subtype.val h), e.measurable.subtype_mk,?_⟩
  intro A hA
  rw [← (MeasurableEmbedding.subtype_coe PeriodDisk.patch_measurable).measurableSet_image,
    ← image_comp]
  exact e.measurableSet_image' hA

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X} (s : Resolution (area ν) p)
    (sys : PeriodDisk.BolzaSystole p) (o : Mirrors.SectorOrbit (area ν) p)
    (charts : ∀ x, Disk.Chart ν (p x)) (k : Fin 96)

theorem emb :
    MeasurableEmbedding (fun z : Triangle.T => (triangleAtlas ν s sys o charts).chart k z) := by
  let D := PeriodDisk.patch
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have c : Continuous (D.restrict (p o.center)) :=
    continuousOn_iff_continuous_restrict.mp ((charts o.center).cont.mono PeriodDisk.patch_small)
  have i : Function.Injective (D.restrict (p o.center)) := fun z w e =>
    Subtype.ext (sys.embedded o.center z.property w.property e)
  have e := (c.isClosedEmbedding i).measurableEmbedding
  exact (o.mirrors.embedding (o.word k)).comp (e.comp patchEmb)

theorem tile_image : (triangleAtlas ν s sys o charts).chart k '' Triangle.T =
    (triangleAtlas ν s sys o charts).tile k := by
  change (o.mirrors.act (o.word k) ∘ (p o.center ∘ Triangle.cpx)) '' Triangle.T =
    o.mirrors.act (o.word k) '' ((p o.center ∘ Triangle.cpx) '' Triangle.T)
  rw [image_comp]

theorem sub_tile : (triangleAtlas ν s sys o charts).chart k '' Triangle.T ⊆
    (triangleAtlas ν s sys o charts).tile k :=
  (tile_image s sys o charts k).subset

#print axioms emb
#print axioms sub_tile
end
end Bolza.Quasi.Surface
