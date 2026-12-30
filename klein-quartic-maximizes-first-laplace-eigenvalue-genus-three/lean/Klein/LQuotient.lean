import LTorus
import LCGeometry

/-! # The same covering projection for curves and torus charts

The choice of an orthogonal frame at a point does not change the
Lorentz product. Consequently the displacement hypothesis used to
embed a small rectangle follows from the primitive length spectrum. -/
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

open Primitive.Lifted
variable {l : ℕ → ℝ} {U : Primitive.Lifted.Cover l}

/-- An orthogonal change of spatial coordinates at the chosen lift. -/
structure Frame (U : Primitive.Lifted.Cover l) where
  origin : U.Point
  R : Plane ≃L[ℝ] Plane
  orthogonal : ∀ p q, dot (R p) (R q) = dot p q

namespace Frame
variable (w : Frame U)
def lift (p : Plane) : Space := (time p,w.R p)
def map (p : Plane) := U.proj w.origin (w.lift p)

theorem sheet (p : Plane) : upper (w.lift p) := by
  change time p * time p - dot (w.R p) (w.R p) = 1 ∧ 0 < time p
  rw [w.orthogonal,←pow_two,time,sq_sqrt (by positivity)]
  exact ⟨by unfold dot;ring,by positivity⟩

theorem displacement (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (p q : Plane) (eq : w.map p = w.map q) (ne : p ≠ q) :
    cosh (l 0) ≤ separation p q := by
  have g := U.motion (w.sheet p) (w.sheet q) (x:=w.origin) eq (by
    intro e
    exact ne (w.R.injective (congrArg Prod.snd e)))
  have h := g.lower sys sorted
  change cosh (l 0) ≤ time p*time q - dot (w.R p) (w.R q) at h
  rwa [w.orthogonal,dot,←sub_sub] at h
end Frame

/-- Ordinary local hyperbolic volume in an orthogonal frame, independent
of the three lengths or the set of retained pairs. -/
structure Volume (U : Primitive.Lifted.Cover l) [MeasurableSpace U.Point] (μ : Measure U.Point) : Prop where
  measurable : ∀ w : Frame U, Measurable w.map
  images : ∀ w : Frame U, ∀ D, IsCompact D → MeasurableSet (w.map '' D)
  localArea : ∀ w : Frame U, ∀ D, IsCompact D → InjOn w.map D →
    μ.restrict (w.map '' D) = Measure.map w.map ((volume.restrict D).withDensity weight)

variable [MeasurableSpace U.Point] {μ : Measure U.Point}

def Volume.project (v : Volume U μ) (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (w : Frame U) : Projection μ (l 0) where
  proj := w.map
  measurable := v.measurable w
  images := v.images w
  displacement := w.displacement sys sorted
  volumeLaw := v.localArea w

#print axioms Frame.displacement
#print axioms Volume.project

end Patches
end
end Klein.Spline.Deck
