import TwentyLiftDeck

/-! # Recenter the circular reflection at the two antipodal lifts

The change of center in the universal disk is unique up to a unit
factor. At a pair of identified centers this leaves one unknown phase.
-/
namespace Bolza.Quasi.Mirrors
open Triangle (a)
open Metric
noncomputable section
set_option maxHeartbeats 1600000

private theorem shifted {z : ℂ} (h : ‖z‖ < 1) :
    (circle z - (a : ℂ))/(1 - star (a : ℂ)*circle z) = -star z := by
  have e : circle (star (circle z)) = star z := by
    rw [circle_star h,circle_involution (star_inside h)]
  rw [circle,star_star] at e
  rw [show star (a : ℂ) = a from Complex.conj_ofReal _,← neg_sub,neg_div,e]

private theorem shifted_neg {z : ℂ} (h : ‖z‖ < 1) :
    (-circle z - -(a : ℂ))/(1 - star (-(a : ℂ))*(-circle z)) = star z := by
  rw [star_neg,neg_mul_neg,← neg_sub_neg,neg_neg,neg_neg,← neg_sub,neg_div,shifted h,neg_neg]

theorem antipodal_phase {X : Type} {p : X → ℂ → X} (move : Tube.ChangeCenter p) (o : X)
    (same : p o a = p o (-(a : ℂ))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → p o (-circle z) = p o (circle (u*z)) := by
  have ha : ‖(a : ℂ)‖ < 1 := by
    rw [← circle_zero]
    exact circle_inside (by norm_num)
  obtain ⟨r,hr,rp⟩ := move o a (by simpa only [mem_ball,dist_zero_right] using ha)
  obtain ⟨s,hs,sp⟩ := move o (-a) (by simpa only [mem_ball,dist_zero_right,norm_neg] using ha)
  rw [same] at rp
  have rn := norm_ne_zero_iff.mp (show ‖r‖ ≠ 0 by rw [hr]; norm_num)
  let u := star (-s/r)
  have hu : ‖u‖ = 1 := by simp [u,norm_div,hr,hs]
  refine ⟨u,hu,?_⟩
  intro z hz
  have hz' : ‖u*z‖ < 1 := by rwa [norm_mul,hu,one_mul]
  have rw' := rp (circle (u*z)) (by rw [mem_ball,dist_zero_right]; exact circle_inside hz')
  have sw' := sp (-circle z) (by rw [mem_ball,dist_zero_right,norm_neg]; exact circle_inside hz)
  rw [← sw',← rw',shifted hz',shifted_neg hz]
  apply congrArg (p (p o (-(a:ℂ))))
  rw [star_mul,show star u = -s/r from star_star _]
  field_simp
  ring

#print axioms antipodal_phase
end
end Bolza.Quasi.Mirrors
