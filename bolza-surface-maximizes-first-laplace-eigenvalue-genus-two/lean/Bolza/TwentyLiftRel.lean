import TwentyLift
import TwentyDiskRel
import TwentyPole

/-! # The triangle relations from lifted maps -/
namespace Bolza.Quasi.Mirrors
set_option maxHeartbeats 1300000
variable {X : Type} {f : ℂ → X} {F R C : X → X}

theorem Lifts.relations (a : Lifts f F R C) (onto : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x) :
    Relations F R C := by
  refine of_basic (F:=F) (R:=R) (C:=C) (a.flip_twice onto) (a.rot_eight onto)
    (a.cross_twice onto) (a.flip_rot onto) ?_ ?_ a.central
  · intro x
    obtain ⟨z,hz,rfl⟩ := onto x
    rw [a.cross _ hz,a.flip _ (circle_inside hz),a.flip _ hz,a.cross _ (star_inside hz),
      circle_star hz]
  · intro x
    obtain ⟨z,hz,rfl⟩ := onto x
    rw [a.cross _ hz,a.rot _ (circle_inside hz),a.cross _ (spin_inside (circle_inside hz)),
      a.rot _ hz,a.flip _ (spin_inside hz),a.cross _ (star_inside (spin_inside hz)),
      a.rot _ (circle_inside (star_inside (spin_inside hz))),circle_spin_circle hz]

#print axioms Lifts.relations
end Bolza.Quasi.Mirrors
