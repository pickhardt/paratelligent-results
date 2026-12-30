import TwentyMinimum
import TwentyWedge
import TwentyShrink
import TwentyRelations

/-! # Generator identities on the quotient

The central half-turn commutes with the circular mirror on the
quotient. The remaining identities descend directly from the disk.
-/

namespace Bolza.Quasi.Mirrors
set_option maxHeartbeats 1600000
variable {X : Type}

structure Lifts (f : ℂ → X) (F R C : X → X) : Prop where
  flip : ∀ z, ‖z‖ < 1 → F (f z) = f (star z)
  rot : ∀ z, ‖z‖ < 1 → R (f z) = f (spin z)
  cross : ∀ z, ‖z‖ < 1 → C (f z) = f (circle z)
  central : ∀ x, C (R (R (R (R x)))) = R (R (R (R (C x))))

theorem spin_inside {z : ℂ} (hz : ‖z‖ < 1) : ‖spin z‖ < 1 := by
  rw [norm_spin]
  exact hz

theorem star_inside {z : ℂ} (hz : ‖z‖ < 1) : ‖star z‖ < 1 := by
  rw [norm_star]
  exact hz

theorem spin_star_spin (z : ℂ) : spin (star (spin z)) = star z := by
  apply Complex.ext
  · rw [spin_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.conj_re,spin_re,spin_im]
    linear_combination z.re / 2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · rw [spin_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.conj_im,spin_re,spin_im]
    linear_combination (-z.im / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

namespace Lifts
variable {f : ℂ → X} {F R C : X → X} (a : Lifts f F R C)
include a

theorem half {z : ℂ} (hz : ‖z‖ < 1) :
    R (R (R (R (f z)))) = f (-z) := by
  rw [a.rot _ hz,a.rot _ (spin_inside hz),a.rot _ (spin_inside (spin_inside hz)),
    a.rot _ (spin_inside (spin_inside (spin_inside hz))),spin_four]

variable (onto : ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x)
include onto

theorem flip_twice (x : X) : F (F x) = x := by
  obtain ⟨z,hz,rfl⟩ := onto x
  rw [a.flip _ hz,a.flip _ (star_inside hz),star_star]

theorem cross_twice (x : X) : C (C x) = x := by
  obtain ⟨z,hz,rfl⟩ := onto x
  rw [a.cross _ hz,a.cross _ (circle_inside hz),circle_involution hz]

theorem rot_eight (x : X) : R (R (R (R (R (R (R (R x))))))) = x := by
  obtain ⟨z,hz,rfl⟩ := onto x
  have n : ‖-z‖ < 1 := by rw [norm_neg]; exact hz
  rw [a.half hz,a.half n,neg_neg]

theorem flip_rot (x : X) : F (R x) = R (R (R (R (R (R (R (F x))))))) := by
  have s : R (F (R x)) = F x := by
    obtain ⟨z,hz,rfl⟩ := onto x
    rw [a.rot _ hz,a.flip _ (spin_inside hz),a.rot _ (star_inside (spin_inside hz)),
      spin_star_spin,a.flip _ hz]
  rw [← s,a.rot_eight onto]
#print axioms flip_rot
#print axioms cross_twice
end Lifts
end Bolza.Quasi.Mirrors
