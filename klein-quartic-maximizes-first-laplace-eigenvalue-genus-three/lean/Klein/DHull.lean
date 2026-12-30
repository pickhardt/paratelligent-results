import CMPlane
import Mathlib.Tactic.FieldSimp

/-! # The normalized Lorentz barycenter

The hull uses six weights. Normalization sends every choice of weights
to a point of the hyperboloid and recovers the prescribed chord cost.
-/
namespace Klein.Hexagonal
open Real Finset UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- A coordinate of the unnormalized barycenter, also for weights outside the simplex. -/
def moment (v : Corners) (w : Fin 6 → ℝ) (f : UnitVector → ℝ) :=
  ∑ i, w i * f (v i)

theorem gram_moments (v : Corners) (u z : Hull) :
    gram v u z = moment v u.val time * moment v z.val time -
      moment v u.val UnitVector.x * moment v z.val UnitVector.x -
      moment v u.val UnitVector.y * moment v z.val UnitVector.y := by
  unfold gram moment pair
  simp only [sum_mul]
  simp only [mul_sum, mul_sub, sum_sub_distrib, mul_assoc]
  congr 1
  · congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem gram_root_pos (v : Corners) (u : Hull) : 0 < √(gram v u u) :=
  sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (gram_ge v u u))

theorem moment_time_pos (v : Corners) (u : Hull) : 0 < moment v u.val time := by
  calc
    0 < 1 := zero_lt_one
    _ = ∑ i, u.val i * 1 := by simp [u.property.2]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa [pair,base] using large (v i) base) (u.property.1 i)

def develop (v : Corners) (u : Hull) : UnitVector where
  time := moment v u.val time / √(gram v u u)
  x := moment v u.val UnitVector.x / √(gram v u u)
  y := moment v u.val UnitVector.y / √(gram v u u)
  positive := div_pos (moment_time_pos v u) (gram_root_pos v u)
  norm := by
    have h := lt_of_lt_of_le zero_lt_one (gram_ge v u u)
    rw [div_pow, div_pow, div_pow, ← sub_div, ← sub_div, sq_sqrt h.le,
      sq, sq, sq, ← gram_moments, div_self h.ne']

theorem develop_pair (v : Corners) (x y : Hull) :
    (develop v x).pair (develop v y) =
      gram v x y / (√(gram v x x) * √(gram v y y)) := by
  simp only [develop, pair, div_mul_div_comm, ← sub_div, ← gram_moments]

theorem chord_develop (v : Corners) (x y : Hull) :
    chordCost v x y = invCosh ((develop v x).pair (develop v y)) := by
  rw [chordCost, ← develop_pair, max_eq_right (large _ _)]

#print axioms chord_develop
end
end Klein.Hexagonal
