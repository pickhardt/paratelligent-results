import NCReference
import NCSplit
import NZLength
import NZArea

/-! The full collar area estimate and total length are consequences of
the same strip data used to compute the twist. The only choice of width
is an upper bound on the support of the one-sided shear. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open ComplexColumn Gallery
variable [CompactSpace S] [BorelSpace S]

private theorem invert {R t : ℝ} (narrow : R ≤ arctan (sinh 0.98))
    (ht : t ∈ Set.Icc 0 R) : ∃ r ∈ Set.Icc (-0.98:ℝ) 0.98, arctan (sinh r) = t := by
  have c : Continuous (fun x : ℝ => arctan (sinh x)) := continuous_arctan.comp continuous_sinh
  have h : t ∈ Set.Icc (arctan (sinh 0)) (arctan (sinh 0.98)) :=
    ⟨by simpa using ht.1, ht.2.trans narrow⟩
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 0.98 by norm_num) c.continuousOn h
  exact ⟨r,⟨le_trans (by norm_num) hr.1,hr.2⟩,e⟩

structure Surface (p : Generator a) where
  traces : TraceBanks a.domain.calculus
  atlas : Glass.Charts a.sectionData.data.model
  measure : Glass.MeasureData atlas traces
  products : Glass.Isometry atlas traces
  mirrors : Glass.Mirrors g (atlas.read a.projected)
  shear : Shear a mirrors
  full : FullStrips p.seed mirrors
  narrow : ∀ k, (mirrors.collar k).R ≤ arctan (sinh 0.98)
  transition : ∀ k z, ∀ᵐ x ∂rectangle (mirrors.collar k),
    ((mirrors.collar k).density x.2 ^ 2) • p.seed.field z ((shear.strip k).chart x) =
      (shear.axes k x).harmonic (full.q k z (flatPoint x))
  split : Splitting a p.seed shear.m

namespace Surface
variable {a} {p : Generator a} (b : Surface a p)
def height (k : Fin b.mirrors.count) (t : ℝ) :=
  if h : t ∈ Set.Icc 0 (b.mirrors.collar k).R then
    (invert (b.narrow k) h).choose else 0

def restriction : Restriction p.seed b.shear (b.full.periods b.mirrors.length_bound) where
  length _ := rfl
  height := b.height
  height_eq k t h := by
    rw [height,dif_pos h]
    exact (invert (b.narrow k) h).choose_spec.2
  narrow k t h := by
    rw [height,dif_pos h]
    exact (invert (b.narrow k) h).choose_spec.1
  transition := b.transition

def data : MirrorData a p.seed where
  traces := b.traces
  atlas := b.atlas
  measure := b.measure
  products := b.products
  mirrors := b.mirrors
  shear := b.shear
  periods := b.full.periods b.mirrors.length_bound
  restriction := b.restriction
  gauge := b.split.gauge p.canonical
  tensor := b.split.tensor

#print axioms data
end Surface
end Tiles.Triangulation
end
end Klein.Stability
