import RDeveloped
import RChoose
import RWindowArea
import RPolar

/-! Select a representative on the cut surface. A section of the
quotient need not return the specified representative of a seam point.
Restore it at the origin, a set of zero polar area. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}
open _root_.Metric
attribute [local instance] FaceArea.finite
namespace Layout
variable (r : Layout a) (A : FaceArea a r.proj)

def corrected (s : KleinCurve → S) (x : S) (z : ℂ) : S :=
  if z = 0 then x else s (r.window x z)

theorem meas_corrected {s : KleinCurve → S} (ms : Measurable s) (x : S) :
    Measurable (r.corrected s x) :=
  Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const (ms.comp (r.window_measurable x))

theorem correct_bound {s : KleinCurve → S} (ms : MeasurePreserving s A.area μ) (x : S)
    (m : Measure.map (r.window x) hyperbolicPatch ≤ A.area) :
    Measure.map (r.corrected s x) hyperbolicPatch ≤ μ := by
  have e : r.corrected s x =ᵐ[hyperbolicPatch] s ∘ r.window x := by
    have n : ∀ᵐ z ∂hyperbolicPatch, z ≠ 0 := by
      rw [ae_iff]
      simpa using patch_zero
    exact n.mono fun z hz => if_neg hz
  rw [Measure.map_congr e,←Measure.map_map ms.measurable (r.window_measurable x)]
  refine Measure.le_iff.mpr fun E he => ?_
  rw [Measure.map_apply ms.measurable he,←ms.measure_preimage he.nullMeasurableSet]
  exact m _

variable [CompactSpace S] [BorelSpace S] [T2Space S]

theorem choose (bound : ∀ (x : S) (E : Set ℂ), IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
    A.area (r.window x '' E) = hyperbolicPatch E) (h : r.Fundamental) : Nonempty (Selection r) := by
  obtain ⟨s,ms,q⟩ := choose_lift a r.proj r.proj_cont (r.onto h) A.label A.injective
  have pm := selector_preserves (A.preserves r.proj_cont (r.onto h))
    (A.singleton r.proj_cont (r.onto h)) ms q
  refine ⟨⟨⟨r.corrected s,fun x => by simp [corrected],?_⟩,?_⟩⟩
  · intro x
    have m := r.window_bound x A.area fun E he hE => (bound x E he hE).ge
    exact polar_formula _ (r.meas_corrected ms x) (r.correct_bound A pm x m)
  · intro x z hz
    change SamePoint (r.point (r.corrected s x z)) _
    by_cases n : z = 0
    · subst z
      rw [corrected,if_pos rfl]
      exact SamePoint.refl _
    rw [corrected,if_neg n]
    have u := q (r.window x z)
    rw [r.window_in x hz] at u ⊢
    exact (ofCone_eq (r.point_valid _) (r.cover.disk.valid _ (r.site_in x hz))).mp u

#print axioms choose
end Layout
end
end Klein.Stability.Tiles.Triangulation
