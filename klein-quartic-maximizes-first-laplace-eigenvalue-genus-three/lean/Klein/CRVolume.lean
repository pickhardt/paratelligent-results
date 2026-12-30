import CRJacobian

/-! # One covering-plane area formula suffices

All frames, including those with a reflected spatial basis, use
the same hyperbolic density. It is enough to check the measure law
for the projection at the single point chosen by the deck action.
-/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Real Spline.Deck.Patches Spline.Axis MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

namespace Anchored
variable (a : Anchored D)

def baseChart : Spline.Deck.Patches.Frame C.toCover where
  origin := a.origin
  R := ContinuousLinearEquiv.refl ℝ V
  orthogonal _ _ := rfl

structure AreaLaw [MeasurableSpace C.Point] (μ : Measure C.Point) : Prop where
  measurable : Measurable a.baseChart.map
  images : ∀ K, IsCompact K → MeasurableSet (a.baseChart.map '' K)
  localArea : ∀ K, IsCompact K → InjOn a.baseChart.map K →
    μ.restrict (a.baseChart.map '' K) =
      Measure.map a.baseChart.map ((MeasureTheory.volume.restrict K).withDensity weight)

theorem baseArea [MeasurableSpace C.Point] {μ : Measure C.Point}
    (h : Spline.Deck.Patches.Volume C.toCover μ) : a.AreaLaw μ :=
  ⟨h.measurable a.baseChart,h.images a.baseChart,h.localArea a.baseChart⟩

end Anchored

namespace Frames
open Riemann
variable {a : Anchored D} (J : Frames a)

theorem factor (w : Spline.Deck.Patches.Frame C.toCover) :
    w.map = a.baseChart.map ∘ shift w (J.F w.origin) := by
  funext p
  change C.proj w.origin (w.lift p) =
    C.proj a.origin (time (shift w (J.F w.origin) p),shift w (J.F w.origin) p)
  rw [graph,J.down _ _ (w.sheet p)]

variable [MeasurableSpace C.Point] {μ : Measure C.Point}
include J

theorem volume (h : a.AreaLaw μ) : Spline.Deck.Patches.Volume C.toCover μ where
  measurable w := by
    rw [J.factor]
    exact h.measurable.comp (cont _ _).measurable
  images w K c := by
    rw [J.factor,image_comp]
    exact h.images _ (c.image (cont _ _))
  localArea w K c j := by
    rw [J.factor] at j
    have k : InjOn a.baseChart.map (shift w (J.F w.origin) '' K) := by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
      exact congrArg _ (j hp hq e)
    rw [J.factor,image_comp,h.localArea _ (c.image (cont _ _)) k,← shift_measure w _ K c,
      Measure.map_map h.measurable (cont _ _).measurable]

theorem volume_iff : Spline.Deck.Patches.Volume C.toCover μ ↔ a.AreaLaw μ :=
  ⟨a.baseArea,J.volume⟩

#print axioms volume_iff
end Frames
end
end Klein.Pants.Weave.Paving
