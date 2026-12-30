import VGraph
import VRecenter

/-! Eigenfunctions on the disk supply the tests needed in the
first-variation argument. Only first derivatives in ordinary chamber
coordinates enter the regularity assumption. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

open Hurwitz DeckFrame _root_.Metric
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}

namespace Space
variable (a : Space H g)

def Elliptic : Prop :=
  ∀ z, a.domain.calculus.global z → a.domain.lap z = g • a.domain.u z →
    ∃ v : ℂ → Vec, ContDiffOn ℝ 1 v (ball (0:ℂ) 1) ∧
      (∀ y t, ‖y‖ < 1 → ‖t‖ < 1 → Related gamma y t → v y = v t) ∧
      (∀ x : Faces, a.eval.val z x = v (place x.1 x.2.val)) ∧
      ∀ (x : Faces) (b : Bool), (if b then a.eval.dy z x else a.eval.dx z x) =
        gradient (v ∘ place x.1) x.2.val b

variable {a}
theorem lifted (e : a.Elliptic) (s : a.SmoothFields) (h : Constants μ a.spectrum a.repr)
    (p : Projection) (c : Cut (s.triangulate h) sector)
    (z : H) (hz : a.domain.calculus.global z) (m : a.domain.lap z = g • a.domain.u z) :
    (p.chambers c).layout.LiftRegular z := by
  obtain ⟨v,d,k,w,l⟩ := e z hz m
  have coord (x : Faces) : (s.triangulate h).trial x = x.2.val := trial x
  refine ⟨v,d,?_,k,?_⟩
  · intro x
    rw [p.center_eq c,node,coord]
    exact w x
  · intro x b
    have u := place_in x.1 x.2.property.1
    have dv : DifferentiableAt ℝ v (place x.1 x.2.val) :=
      (d.differentiableOn le_rfl).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball] using u))
    have t := recentered (v ∘ place x.1) x.2.property
      (dv.comp _ (place_diff _ x.2.property.1)) b
    change HasDerivAt (fun t => v ((p.chambers c).layout.site x (Layout.axisRay b t)))
      (if b then a.eval.dy z x else a.eval.dx z x) 0
    rw [l]
    apply t.congr_of_eventuallyEq
    filter_upwards [Layout.axisRay_near b] with t ht
    rw [p.site_eq c _ _ ht,coord]
    rfl

theorem modes (e : a.Elliptic) (s : a.SmoothFields) (h : Constants μ a.spectrum a.repr)
    (d : a.Covariance) (p : Projection) (c : Cut (s.triangulate h) sector)
    (r : Selection (p.chambers c).layout) : r.RegularModes where
  constant := a.constant s
  post := a.post d
  regular := fun z hz m => r.regular (lifted e s h p c z hz m)

#print axioms lifted
#print axioms modes
end Space
end
end Klein.Stability.Tiles.Triangulation.Standard
