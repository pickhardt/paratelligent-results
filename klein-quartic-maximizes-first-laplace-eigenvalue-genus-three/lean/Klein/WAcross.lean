import WReflection
import WFixed
import WCore

/-! The neighbour relation remains valid on a neighbourhood of each
side when the point in the other chart is reflected. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

open Hurwitz DeckFrame Symmetry.Projective ComplexColumn
open scoped ComplexConjugate

theorem adjacent (i : Face) (s : Wall) {z : ℂ} (h : ‖z‖ < 1) :
    Related gamma (place (reflect false s i) z) (place i (Glass.change s z)) := by
  rw [← identify_mirror fixed_glass s h]
  obtain ⟨k,r⟩ := labelled_element (Atlas.wall s)
  have t : (item i).times (item k) = item (reflect false s i) := by
    rw [r,enumeration,enumeration,Atlas.crossing]
    rfl
  have p := named_mul _ _ (frame_named i) (wall_named s k r) t
  have n := swap_maps h
  have e := equivalent _ _ (frame_named _) p n
  rw [compose _ _ n] at e
  rw [place_at _ h,place_at _ (mirror_in s h),mirrorMap,
    swap_involution ((DeckFrame.wall s).maps n)]
  exact orbit_conj ((DeckFrame.frame _).maps n) e

def diskRead (u : UpperUniformization) (f : KleinCurve → ℝ) (z : ℂ) :=
  f (u.p (upperPoint z))

theorem period (u : UpperUniformization) (f : KleinCurve → ℝ) (x y : ℂ)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (e : Related gamma x y) :
    diskRead u f x = diskRead u f y :=
  congrArg f ((u.data.exact_fibers hx hy).mpr e)

theorem across_read (u : UpperUniformization) (f : KleinCurve → ℝ) (P : RealField)
    (e : ∀ (i : Face) (z : ℂ), ‖z‖ < 0.4 → P i z = diskRead u f (place i z))
    (i : Face) (s : Wall) (z : ℂ) (a : ‖z‖ < 0.4) (b : ‖Glass.change s z‖ < 0.4) :
    P (reflect false s i) z = P i (Glass.change s z) := by
  rw [e _ _ a,e _ _ b]
  exact period _ _ _ _ (place_in _ (by linarith only [a]))
    (place_in _ (by linarith only [b])) (adjacent _ _ (by linarith only [a]))

#print axioms across_read
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
