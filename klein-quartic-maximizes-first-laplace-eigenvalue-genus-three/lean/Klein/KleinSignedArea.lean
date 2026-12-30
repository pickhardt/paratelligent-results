import KleinTransport
import KleinSignedJac

/-! # The area law in signed normal distance, on the actual face space -/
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
variable (u : UpperUniformization)

theorem ann_compact (E : Set StripPoint) (c : IsCompact E) (s : E ⊆ annulus) :
    u.area (annPoint u '' E) = annMeasure E := by
  let f : StripPoint → ℂ := tube.F ∘ flatChange
  have t : Continuous f := tube.smooth.continuous.comp flatChange_cont
  have i : Set.InjOn f E := fun _ hx _ hy h =>
    ann_inj u (s hx) (s hy) (congrArg u.data.disk.point h)
  have b : f '' E ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_ball_zero_iff.mpr (tube.inside _)
  have j : Set.InjOn u.data.disk.point (f '' E) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg f (ann_inj u (s hx) (s hy) e)
  rw [show annPoint u = u.data.disk.point ∘ f from rfl,Set.image_comp,
    lift_area u _ (c.image t) b j]
  exact signed_area E c s i

theorem ann_area :
    Measure.map (annChart u) ((fullRectangle (mark 18)).withDensity fullJac) =
      μ.restrict (annRegion u) :=
  ann_pull u (ann_transport u (ann_compact u))

#print axioms ann_area
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
