import DCuffFrame
import DNet
import CKReference

/-! # Chords between consecutive cuffs of the symmetric hexagon

The endpoints are measured from the feet of the intervening seam. In a
Lorentz frame based at one foot, the cuffs are parallel translates of the
same axis. The formula below includes the feet and the opposite endpoints.
-/

namespace Klein.Hexagonal.KleinMap
open Real UnitVector Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

private theorem develop_test (v : Corners) (u : Hull) (p : UnitVector) :
    pair (develop v u) p =
      (∑ k, u.val k * pair (v k) p) / √(gram v u u) := by
  simp only [develop, pair, moment, div_mul_eq_mul_div, ← sub_div, sum_mul,
    mul_sub, sum_sub_distrib, mul_assoc]

/-- Endpoint pairings characterize a specified arclength point on the edge. -/
private theorem arc_at {a t : ℝ} {v : Corners} {i : Fin 6}
    (ha : 0 < a) (ht : t ∈ Icc 0 a) (h : pair (v i) (v (i+1)) = cosh a)
    (p : UnitVector) (h₀ : pair (v i) p = cosh t)
    (h₁ : pair (v (i+1)) p = cosh (a-t)) :
    develop v (arcPoint i a t) = p := by
  apply eq_of_pair_one
  rw [develop_test, arc_eval i ha ht, h₀, h₁, arc_norm ha h ht]
  have e : sinh (a-t) * cosh t + sinh t * cosh (a-t) = sinh a := by
    rw [mul_comm (sinh t), ← sinh_add, sub_add_cancel]
  rw [e, arcMass, div_self (div_pos (sinh_pos_iff.mpr ha) (denominator ha ht)).ne']

private theorem north_pair (a t : ℝ) :
    pair (north a base) (north t base) = cosh (a-t) := by
  simp [north,swap,east,base,pair,cosh_sub]

private theorem north_difference (a t : ℝ) :
    north (a-t) base = north a (north (-t) base) := by
  apply equal_xy <;> simp [north,swap,east,base,sinh_sub]
  ring

variable {a t : ℝ} (ha : 0 < a)
include ha

private theorem rim_zero (ht : t ∈ Icc 0 a) :
    develop (tile a a a) (rim 0 a t) = north (a-t) base := by
  refine arc_at (i:=0) ha ht (edge_pair ha ha ha 0) _ ?_ ?_
  · change pair (north a base) _ = _
    rw [north_pair, sub_sub_cancel]
  · change pair base _ = _
    simp [pair,north,swap,east,base]

private theorem rim_one (ht : t ∈ Icc 0 a) :
    develop (tile a a a) (rim 1 a t) = east (crossing a a a) (north t base) := by
  refine arc_at (i:=2) ha ht (edge_pair ha ha ha 2) _ ?_ ?_
  · change pair (east (crossing a a a) base) _ = _
    rw [pair_east, pair_base]
    simp [north,swap,east,base]
  · change pair (east (crossing a a a) (north a base)) _ = _
    rw [pair_east, north_pair]

private theorem rim_two_start (ht : t ∈ Icc 0 a) :
    develop (tile a a a) (rim 2 a t) =
      east (crossing a a a) (north a (east (-crossing a a a) (north (-t) base))) := by
  let d := crossing a a a
  refine arc_at (i:=4) ha ht (edge_pair ha ha ha 4) _ ?_ ?_
  · change pair (east d (north a (east (-d) base))) _ = _
    rw [pair_east, pair_north, pair_east, pair_base]
    simp [north,swap,east,base]
  · change pair (north a (east d base)) _ = _
    rw [endpoint' ha ha ha, pair_east, pair_north, pair_east, north_pair,
      show -a - -t = -(a-t) by ring, cosh_neg]

private theorem rim_two_end (ht : t ∈ Icc 0 a) :
    develop (tile a a a) (rim 2 a t) =
      north a (east (crossing a a a) (north (-(a-t)) base)) := by
  let d := crossing a a a
  refine arc_at (i:=4) ha ht (edge_pair ha ha ha 4) _ ?_ ?_
  · change pair (east d (north a (east (-d) base))) _ = _
    rw [endpoint ha ha ha, pair_north, pair_east, north_pair,
      show -a - -(a-t) = -t by ring, cosh_neg]
  · change pair (north a (east d base)) _ = _
    rw [pair_north, pair_east, pair_base]
    change cosh (-(a-t)) * 1 + sinh (-(a-t)) * 0 = _
    rw [cosh_neg, mul_one, mul_zero, add_zero]

theorem seam_cosh :
    cosh (crossing a a a) = cosh a / (cosh a - 1) := by
  have hp := one_lt_cosh.mpr ha.ne'
  apply (eq_div_iff (sub_pos.mpr hp).ne').mpr
  apply mul_right_cancel₀ (show cosh a + 1 ≠ 0 by linarith)
  linear_combination seam_equation ha ha a + cosh (crossing a a a) * cosh_sq_sub_sinh_sq a

omit ha in
/-- Exact hyperbolic chord cost from side j to the next cuff.
The two arclengths are measured from their common perpendicular. -/
theorem side_cost (a : ℝ) (ha : 0 < a) (j : Fin 3) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 a) (hy : y ∈ Set.Icc 0 a) :
    Real.cosh (chordCost (tile a a a) (rim j a (a-x)) (rim (j+1) a y)) =
      (Real.cosh a / (Real.cosh a - 1)) * Real.cosh x * Real.cosh y -
        Real.sinh x * Real.sinh y := by
  have hu : a-x ∈ Set.Icc 0 a := ⟨sub_nonneg.mpr hx.2, sub_le_self a hx.1⟩
  rw [chord_dist, cosh_dist, ← seam_cosh ha]
  fin_cases j
  · change pair (develop _ (rim 0 _ _)) (develop _ (rim 1 _ _)) = _
    rw [rim_zero ha hu, rim_one ha hy, sub_sub_cancel]
    simp only [pair,north,swap,east,base]
    ring
  · change pair (develop _ (rim 1 _ _)) (develop _ (rim 2 _ _)) = _
    rw [rim_one ha hu, rim_two_start ha hy, pair_east, north_difference, pair_north]
    simp only [pair,north,swap,east,base,cosh_neg,sinh_neg]
    ring
  · change pair (develop _ (rim 2 _ _)) (develop _ (rim 0 _ _)) = _
    rw [rim_two_end ha hu, rim_zero ha hy, sub_sub_cancel, north_difference, pair_north]
    simp only [pair,north,swap,east,base,cosh_neg,sinh_neg]
    ring

#print axioms side_cost
end
end Klein.Hexagonal.KleinMap
