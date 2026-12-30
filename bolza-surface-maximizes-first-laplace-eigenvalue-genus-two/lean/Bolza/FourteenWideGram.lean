import FourteenWideRead
import FourteenWideCircle
import FourteenWideBounds
import FourteenGram
import FourteenRiemann

/-! Four lifted curves on the large parameter disk. All periods in the
signed norm are integrals on these specified curves. -/
namespace Bolza.PC.Wide.Parameters
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable (a : Parameters)

theorem small (i : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖8 * (circles i).ratio a.eighth t‖ ≤ 1/2 := by
  have e : ∀ x y : ℂ, 8 * ((a.eighth.b*x^3+(a.eighth.c*x^2+a.eighth.e))/y) =
      (a.b*x^3+(a.c*x^2+a.e))/y := by
    intro x y
    simp only [eighth,tiny]
    ring
  rw [Cycle.ratio,e,norm_div,div_le_iff₀
    (norm_pos_iff.mpr (pow_ne_zero 2 ((circles i).y_ne t ht))), (circles i).equation t ht]
  exact circle_half a _ (circles_round i t ht)

theorem lifted (i : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ 1.2) :
    (circles i).ClosedLift a.eighth (8*z) := by
  apply Cycle.closed_lift
  intro t ht
  rw [mul_comm 8 z,mul_assoc,norm_mul]
  exact (mul_le_mul hz (a.small i t ht) (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)

theorem on_curve (i : Fin 4) (z : ℂ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((circles i).moving a.eighth (8*z) t)^2 = a.poly z ((circles i).x t) := by
  rw [Cycle.moving_equation _ _ _ _ ht,expand]

theorem gram (r : SecondKind Fixed.form) (u v : ℂ) :
    1.35 * (‖u‖^2+‖v‖^2) ≤ hodgeMass (u • a.column 0 + v • a.column 1) := by
  rw [← a.reconstruct r 0 a.small, ← a.reconstruct r 1 a.small,
    Monic.column_mass _ _ size_lower]
  exact gram_lower a.C a.enclosure normalization size_lower u v

#print axioms lifted
#print axioms on_curve
#print axioms gram
end
end Bolza.PC.Wide.Parameters
