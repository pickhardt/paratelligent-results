import TwentyLiftPoint
import TwentyDescentModel
import TwentyFrame
import TwentyCover

/-! # A mirror frame from the fibers of one disk

The mark records three symmetries of the fibers and a single
antipodal identification. The frame uses the same centered
projection and the ordinary area of the surface.
-/
namespace Bolza.Quasi.Mirrors
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {X : Type} {f : ℂ → X}

structure Mark (f : ℂ → X) : Prop where
  flip : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (star z) = f (star w)
  rot : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (spin z) = f (spin w)
  cross : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → f z = f w → f (circle z) = f (circle w)
  pair : f Triangle.a = f (-(Triangle.a : ℂ))

theorem Descent.mark (d : Descent f) : Mark f := by
  refine ⟨d.flip,d.rot,d.cross,?_⟩
  have zero : ‖(0 : ℂ)‖ < 1 := by norm_num
  have h := circle_inside zero
  have u := d.period (-(circle 0)) (by rwa [norm_neg])
  rw [← circle_half h,circle_involution zero,neg_zero,circle_zero] at u
  exact u

namespace Mark
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure X} {p : X → ℂ → X} {o : X}
    (m : Mark (p o)) (centered : Tube.Centered p) (sys : PeriodDisk.BolzaSystole p)
    (charts : ∀ y, Disk.Chart ν (p y))

include m centered sys charts in
theorem exists_frame :
    ∃ f : Frame (Surface.area ν), Surface.Isometric p f ∧ Lifts (p o) (f.g 0) (f.g 1) (f.g 2) := by
  choose b hb e using onto_center centered o
  refine Lifts.frame (F:=p o ∘ star ∘ b) (R:=p o ∘ spin ∘ b) (C:=p o ∘ circle ∘ b)
    (x:=o) ?_ centered sys charts
  exact Lifts.of_point centered sys o (fun z hz => m.flip _ _ (hb _) hz (e _))
    (fun z hz => m.rot _ _ (hb _) hz (e _)) (fun z hz => m.cross _ _ (hb _) hz (e _)) m.pair

def frame : Frame (Surface.area ν) := (m.exists_frame centered sys charts).choose

theorem isometric : Surface.Isometric p (m.frame centered sys charts) :=
  (m.exists_frame centered sys charts).choose_spec.1

theorem lift : Lifts (p o) ((m.frame centered sys charts).g 0)
    ((m.frame centered sys charts).g 1) ((m.frame centered sys charts).g 2) :=
  (m.exists_frame centered sys charts).choose_spec.2

#print axioms Descent.mark
#print axioms frame
#print axioms isometric
#print axioms lift
end Mark
end
end Bolza.Quasi.Mirrors
