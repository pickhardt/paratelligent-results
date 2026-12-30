import YConstruct
import YProjectBound

/-! # L² regularity before the choice of a vector field
Use the scalar restrictions to see the shear as a measurable field.
The harmonic projection follows directly from the periods. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

open ProjectionLaw
open private invert from XCollars
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

def fixedPeriods := (full s (quadraticBand s) tube).periods (mirrors s tube).length_bound

def heightAt (t : ℝ) :=
  if h : t ∈ Set.Icc 0 width then (invert narrow h).choose else 0

def restrictSeed : Restriction (generator s).seed (fixedShear s) (fixedPeriods s) where
  length _ := rfl
  height _ := heightAt
  height_eq _ t h := by
    have i : t ∈ Set.Icc 0 width := h
    rw [heightAt,dif_pos i]
    exact (invert narrow i).choose_spec.2
  narrow _ t h := by
    have i : t ∈ Set.Icc 0 width := h
    rw [heightAt,dif_pos i]
    exact (invert narrow i).choose_spec.1
  transition _ := shear_formula s

theorem shear_Lp (p : ℝ≥0∞) : MemLp (fixedShear s).m p μ :=
  shear_memLp (fixedShear s) (s.analysis.realized u).tiling.plane (restrictSeed s) p

theorem projection {w : Faces → ℂ} (hw : w ∈ harmonicSpace (generator s).seed.disks) :
    productL μ (residual (generator s).seed (fixedShear s) (fixedPeriods s)) w = 0 :=
  (ProjectionLaw.orthogonal (restrictSeed s) (generator s).canonical hw).2

#print axioms shear_Lp
#print axioms projection
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
