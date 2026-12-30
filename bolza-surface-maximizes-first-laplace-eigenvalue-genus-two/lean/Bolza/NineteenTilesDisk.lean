import NineteenTilesBase
import NineteenActionTile

/-! # Generating all tiles from one disk and the mirror action

The hypotheses on the orbit are a covering up to area zero and
pairwise null overlaps. The same words determine both the integration
charts and the action on column representatives. -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Set Lens
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem Frame.embedding (f : Frame μ) (w : List (Fin 3)) : MeasurableEmbedding (f.act w) := by
  induction w with
  | nil => exact (MeasurableEquiv.refl X).measurableEmbedding
  | cons i w ih => exact (f.g i).measurableEmbedding.comp ih

theorem Frame.carry (f : Frame μ) (w : List (Fin 3)) (s : Set X) :
    MeasurePreserving (f.act w) (μ.restrict s) (μ.restrict (f.act w '' s)) := by
  have h := f.embedding w
  refine ⟨h.measurable,?_⟩
  have e := h.restrict_map μ (f.act w '' s)
  rw [(f.preserves w).map_eq,preimage_image_eq s h.injective] at e
  exact e.symm

def baseTile (p : X → ℂ → X) (x : X) := (p x ∘ Triangle.cpx) '' Triangle.T

theorem measurable_base [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X} (sys : PeriodDisk.BolzaSystole p)
    (x : X) (h : Disk.Chart ν (p x)) : MeasurableSet (baseTile p x) := by
  let s := PeriodDisk.patch
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have c : Continuous (s.restrict (p x)) :=
    continuousOn_iff_continuous_restrict.mp (h.cont.mono PeriodDisk.patch_small)
  have i : Function.Injective (s.restrict (p x)) := fun z w e =>
    Subtype.ext (sys.embedded x z.property w.property e)
  have e := (c.isClosedEmbedding i).measurableEmbedding
  let A := Triangle.cpx '' Triangle.T
  have m := Triangle.cpx.measurableEmbedding.measurableSet_image' Triangle.measurable_T
  have eq : baseTile p x = s.restrict (p x) '' ((↑) ⁻¹' A : Set s) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hz' : Triangle.cpx z ∈ A := ⟨z,hz,rfl⟩
      exact ⟨⟨Triangle.cpx z,Triangle.inside hz'⟩,hz',rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨w,hw,eq⟩ := (show (z : ℂ) ∈ A from hz)
      exact ⟨w,hw,congrArg (p x) eq⟩
  rw [eq]
  exact e.measurableSet_image' (measurable_subtype_coe m)

structure SectorOrbit (μ : Measure X) (p : X → ℂ → X) where
  center : X
  mirrors : Frame μ
  word : Fin 96 → List (Fin 3)
  zero : word 0 = []
  separated : ∀ ⦃i j⦄, i ≠ j →
    AEDisjoint μ (mirrors.act (word i) '' baseTile p center)
      (mirrors.act (word j) '' baseTile p center)
  cover : (⋃ k, mirrors.act (word k) '' baseTile p center) =ᵐ[μ] Set.univ

namespace SectorOrbit
attribute [local instance] Model.meas Model.finite
variable {m : Model} [TopologicalSpace m.X] [T2Space m.X] [BorelSpace m.X]
    {ν : Measure m.X} {p : m.X → ℂ → m.X} (a : SectorOrbit m.μ p)
    (area : m.μ = ENNReal.ofReal (4*Real.pi) • ν)
    (sys : PeriodDisk.BolzaSystole p) (charts : ∀ x, Disk.Chart ν (p x))

def atlas (a : SectorOrbit m.μ p)
    (area : m.μ = ENNReal.ofReal (4*Real.pi) • ν)
    (sys : PeriodDisk.BolzaSystole p) (charts : ∀ x, Disk.Chart ν (p x)) :
    TriangleCover m Triangle.P Triangle.Q where
  valid := Triangle.valid
  chart k := a.mirrors.act (a.word k) ∘ (p a.center ∘ Triangle.cpx)
  tile k := a.mirrors.act (a.word k) '' baseTile p a.center
  measurable k := ((a.mirrors.embedding (a.word k)).measurableSet_image'
    (measurable_base sys a.center (charts a.center))).nullMeasurableSet
  overlap := a.separated
  cover := a.cover
  maps := by
    intro k
    have h := Triangle.base_area sys a.center (charts a.center)
    rw [← area] at h
    exact (a.mirrors.carry (a.word k) (baseTile p a.center)).comp h

theorem words : Words (a.atlas area sys charts).tiles a.mirrors := by
  refine ⟨a.word,Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun y => ?_⟩
  intro k
  change a.mirrors.act (a.word k) _ = a.mirrors.act (a.word k)
    (a.mirrors.act (a.word 0) _)
  rw [a.zero]
  rfl

#print axioms atlas
#print axioms words
end SectorOrbit
end
end Bolza.Quasi.Mirrors
