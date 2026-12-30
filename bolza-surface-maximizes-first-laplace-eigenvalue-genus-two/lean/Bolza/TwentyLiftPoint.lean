import TwentyLiftAngle

/-! # One antipodal identification forces the axial period

The half-turn conjugated by the circular mirror fixes the disk center.
Its remaining rotation factor squares to one by local injectivity.
The identity factor is impossible since the half-turn is nontrivial.
-/
namespace Bolza.Quasi.Mirrors
open Triangle (a)
open PeriodDisk Metric
noncomputable section
set_option maxHeartbeats 2300000
variable {X : Type} {p : X → ℂ → X} {F R C : X → X}

theorem antipodal_period (move : Tube.ChangeCenter p) (sys : BolzaSystole p)
    (o : X) {J : X → X} (half : ∀ z, ‖z‖ < 1 → J (p o z) = p o (-z))
    (cross : ∀ z, ‖z‖ < 1 → C (p o z) = p o (circle z))
    (same : p o a = p o (-(a : ℂ))) :
    ∀ z : ℂ, ‖z‖ < 1 → p o (axial z) = p o z := by
  obtain ⟨u,hu,e⟩ := antipodal_phase move o same
  have rot {z : ℂ} (hz : ‖z‖ < 1) : ‖u*z‖ < 1 := by rwa [norm_mul,hu,one_mul]
  let t : ℂ := (radius : ℂ)
  have nt : ‖t‖ = radius := by rw [show t = (radius : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg radius_pos.le]
  have tn : t ≠ 0 := norm_pos_iff.mp (nt.symm ▸ radius_pos)
  have ts : ‖t‖ < 1 := nt.trans_lt radius_small
  have tm : t ∈ patch := by rw [patch,mem_closedBall,dist_zero_right,nt]
  have pair : p o (circle (u*(u*t))) = p o (circle t) := by
    rw [← e (u*t) (rot ts),← half _ (circle_inside (rot ts)),
      ← e t ts,half _ (by rw [norm_neg]; exact circle_inside ts),neg_neg]
  have eq : p o (u*(u*t)) = p o t := by
    have g := congrArg C pair
    rw [cross _ (circle_inside (rot (rot ts))),cross _ (circle_inside ts),
      circle_involution (rot (rot ts)),circle_involution ts] at g
    exact g
  have s : u*u = 1 := by
    apply mul_right_cancel₀ tn
    rw [mul_assoc,one_mul]
    exact sys.embedded o (by rw [patch,mem_closedBall,dist_zero_right,norm_mul,hu,one_mul,
      norm_mul,hu,one_mul,nt]) tm eq
  have b : u ≠ 1 := by
    intro h
    have w := e (circle t) (circle_inside ts)
    rw [h,one_mul,circle_involution ts] at w
    have j : -t = t := sys.embedded o
      (by rw [patch,mem_closedBall,dist_zero_right,norm_neg,nt]) tm w
    exact tn (CharZero.neg_eq_self_iff.mp j)
  have k := (mul_eq_zero.mp (show (u-1)*(u+1) = 0 by rw [sub_mul,one_mul,mul_add,mul_one,s]; ring)).resolve_left (sub_ne_zero.mpr b)
  have m : u = -1 := eq_neg_of_add_eq_zero_left k
  intro z hz
  have n : ‖-z‖ < 1 := by rwa [norm_neg]
  have g := e (circle (-z)) (circle_inside n)
  rw [circle_involution n,neg_neg,m,neg_one_mul,circle_half n,neg_neg] at g
  exact g.symm

theorem Lifts.of_point [TopologicalSpace X] (centered : Tube.Centered p)
    (sys : BolzaSystole p) (o : X)
    (flip : ∀ z, ‖z‖ < 1 → F (p o z) = p o (star z))
    (rot : ∀ z, ‖z‖ < 1 → R (p o z) = p o (spin z))
    (cross : ∀ z, ‖z‖ < 1 → C (p o z) = p o (circle z))
    (same : p o a = p o (-(a : ℂ))) :
    Lifts (p o) F R C := by
  apply Lifts.of_period (onto_center centered o) flip rot cross
  apply antipodal_period centered.move sys o (J:=fun x => R (R (R (R x)))) _ cross same
  intro z hz
  change R (R (R (R (p o z)))) = p o (-z)
  rw [rot _ hz,rot _ (spin_inside hz),rot _ (spin_inside (spin_inside hz)),
    rot _ (spin_inside (spin_inside (spin_inside hz))),spin_four]

theorem Lifts.of_fixed [TopologicalSpace X] (centered : Tube.Centered p)
    (sys : BolzaSystole p) (o : X)
    (flip : ∀ z, ‖z‖ < 1 → F (p o z) = p o (star z))
    (rot : ∀ z, ‖z‖ < 1 → R (p o z) = p o (spin z))
    (cross : ∀ z, ‖z‖ < 1 → C (p o z) = p o (circle z))
    (fixed : R (R (R (R (C o)))) = C o) :
    Lifts (p o) F R C := by
  apply of_point centered sys o flip rot cross
  have e := cross 0 (by norm_num)
  rw [centered.center,circle_zero] at e
  have hz : ‖(a:ℂ)‖ < 1 := by
    rw [← circle_zero]
    exact circle_inside (by norm_num)
  rw [e,rot _ hz,rot _ (spin_inside hz),rot _ (spin_inside (spin_inside hz)),
    rot _ (spin_inside (spin_inside (spin_inside hz))),spin_four] at fixed
  exact fixed.symm

#print axioms Lifts.of_fixed
#print axioms antipodal_period
#print axioms Lifts.of_point
end
end Bolza.Quasi.Mirrors
