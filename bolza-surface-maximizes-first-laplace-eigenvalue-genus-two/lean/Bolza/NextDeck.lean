import NextDeckBase
import SeventeenShift
import Mathlib.Tactic.FinCases

/-! # Octagon translations and the dihedral symmetries

Each directed side pairing is a disk shift. Rotation advances its index
and reflection across the real axis negates that index. These identities
hold on the entire complex plane with Lean's convention for division. -/

namespace Bolza.Quasi.Mirrors.Oct
open Metric
noncomputable section
set_option maxHeartbeats 1800000

theorem dir_small (j : Fin 8) : ‖dir j‖ < 1 := by
  have h : ‖(axialOffset : ℂ)‖ < 1 := by
    simpa [axial] using axial_inside (z:=0) (by norm_num)
  have it (n : ℕ) : ‖spin^[n] (axialOffset : ℂ)‖ < 1 := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact spin_inside ih
  exact it _

private theorem neg_dir_ball (j : Fin 8) : -dir j ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_neg]
  exact dir_small j

theorem move_den (j : Fin 8) {z : ℂ} (hz : ‖z‖ < 1) : 1+star (dir j)*z ≠ 0 := by
  have t : z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  simpa only [star_neg,neg_mul,sub_neg_eq_add] using Tube.shift_denom (neg_dir_ball j) t

theorem move_small (j : Fin 8) {z : ℂ} (hz : ‖z‖ < 1) : ‖move j z‖ < 1 := by
  have t : z ∈ ball (0 : ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  have b := Tube.shift_ball (neg_dir_ball j) (norm_one (α:=ℂ)) t
  simpa only [mem_ball,dist_zero_right,Tube.shift,one_mul,star_neg,neg_mul,sub_neg_eq_add,
    move,shift] using b

theorem path_small (l : List (Fin 8)) {z : ℂ} (hz : ‖z‖ < 1) : ‖path l z‖ < 1 := by
  induction l with
  | nil => exact hz
  | cons j l ih => exact move_small j ih

theorem move_zero (z : ℂ) : move 0 z = axial z := by
  change (z + (axialOffset : ℂ)) / (1 + star (axialOffset : ℂ)*z) = _
  rw [show star (axialOffset : ℂ) = (axialOffset : ℂ) from Complex.conj_ofReal _]
  rfl

theorem dir_spin (j : Fin 8) : spin (dir j) = dir (j+1) := by
  fin_cases j <;> try rfl
  let a := (axialOffset : ℂ)
  change spin (spin (spin (spin (spin (spin (spin (spin a))))))) = a
  rw [spin_four,spin_four,neg_neg]

private theorem spin_injective : Function.Injective spin := by
  intro z w e
  have t := congrArg (fun x => spin (spin (spin x))) e
  simpa only [spin_four,neg_inj] using t

theorem dir_star (j : Fin 8) : star (dir j) = dir (-j) := by
  have it (n : ℕ) : star (dir n) = dir (-(n : Fin 8)) := by
    induction n with
    | zero => exact Complex.conj_ofReal _
    | succ n ih =>
      rw [Nat.cast_succ,← dir_spin]
      apply spin_injective
      rw [spin_star_spin,ih,dir_spin,show -((n : Fin 8)+1)+1 = -(n : Fin 8) by abel]
  have e : (↑j.val : Fin 8) = j := by fin_cases j <;> rfl
  simpa only [e] using it j.val

theorem move_spin (j : Fin 8) (z : ℂ) :
    spin (move j z) = move (j+1) (spin z) := by
  let u : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)
  have n : ‖u‖ = 1 := by simpa [u,spin] using norm_spin 1
  have i : star u * u = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,n]
    norm_num
  rw [move,move,← dir_spin,shift,shift]
  change u * ((z+dir j)/(1+star (dir j)*z)) =
    (u*z+u*dir j)/(1+star (u*dir j)*(u*z))
  rw [star_mul,mul_assoc (star (dir j)),← mul_assoc (star u),i,one_mul,← mul_add,mul_div_assoc]

theorem move_star (j : Fin 8) (z : ℂ) :
    star (move j z) = move (-j) (star z) := by
  rw [move,move,← dir_star,shift,shift,star_div₀,star_add,star_add,star_one,star_mul,mul_comm (star z)]

#print axioms dir_small
#print axioms move_den
#print axioms move_small
#print axioms path_small
#print axioms move_zero
#print axioms dir_spin
#print axioms dir_star
#print axioms move_spin
#print axioms move_star
end
end Bolza.Quasi.Mirrors.Oct
