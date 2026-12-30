import KleinPatch
import KleinJac
import KleinLiftArea

/-! # The hyperbolic area law on the half collar -/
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

variable (u : UpperUniformization) (g : ℝ)

theorem inCurve_area (E : Set StripPoint) (c : IsCompact E) (s : E ⊆ half) :
    u.area (inCurve u '' E) = bandArea g E := by
  have t := tube.smooth.continuous
  have i : Set.InjOn tube.F E := fun _ hx _ hy h =>
    half_inj u (s hx) (s hy) (congrArg u.data.disk.point h)
  have b : tube.F '' E ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_ball_zero_iff.mpr (tube.inside x)
  have j : Set.InjOn u.data.disk.point (tube.F '' E) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg tube.F (half_inj u (s hx) (s hy) e)
  rw [show inCurve u = u.data.disk.point ∘ tube.F from rfl,Set.image_comp,
    lift_area u _ (c.image t) b j]
  exact tube_area g E c s i

theorem fromCurve_area :
    Measure.map (fromCurve u) (u.area.restrict (patchSet u)) = bandArea g := by
  let m := Measure.map (fromCurve u) (u.area.restrict (patchSet u))
  haveI : IsFiniteMeasure u.area := u.data.finite
  have test (E : Set StripPoint) (h : MeasurableSet E) :
      m E = u.area (inCurve u '' (E ∩ half)) := by
    unfold m
    rw [Measure.map_apply (fromCurve_meas u) h,
      Measure.restrict_apply ((fromCurve_meas u) h),fromCurve_slice]
  apply Measure.ext
  intro E h
  have p : m E = m (E ∩ half) := by
    rw [test E h,test _ (h.inter half_meas),Set.inter_assoc,Set.inter_self]
  have q : bandArea g E = bandArea g (E ∩ half) := by
    apply measure_congr
    filter_upwards [supported g] with x hx
    exact propext ⟨fun a => ⟨a,hx⟩,fun a => a.1⟩
  change m E = _
  rw [p,q,(h.inter half_meas).measure_eq_iSup_isCompact m,
    (h.inter half_meas).measure_eq_iSup_isCompact (bandArea g)]
  refine iSup_congr fun K => iSup_congr fun sub => iSup_congr fun c => ?_
  have b := sub.trans Set.inter_subset_right
  rw [test _ c.measurableSet,Set.inter_eq_self_of_subset_left b]
  exact inCurve_area u g K c b

#print axioms inCurve_area
#print axioms fromCurve_area
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
