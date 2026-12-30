import EighteenResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Rescaling weak solutions

The odd and full responses are divided by the third power of the
radius. The even response is divided by its fourth power. -/
namespace Bolza.Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

theorem div_norm (x : H) {d : ℝ} (hd : 0 < d) : ‖d⁻¹ • x‖ = ‖x‖ / d := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul]

theorem Scalar.scale {a u : H} {g : L} (w : Scalar a u g) (d : ℝ) :
    Scalar (d • a) (d • u) (d • g) := by
  constructor
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,← w.test]
  ring

theorem Vector.scale {b g : L} {u : H} (w : Vector b u g) (d : ℝ) :
    Vector (d • b) (d • u) (d • g) := by
  constructor
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
    real_inner_smul_right,← w.test]
  ring

namespace Solution
variable (w : Solution H L) (d : ℝ)

def scaled : Solution H L where
  a := d⁻¹ • w.a
  b := d⁻¹ • w.b
  f := d⁻¹ • w.f
  h := d⁻¹ • w.h
  df := d⁻¹ • w.df
  dh := d⁻¹ • w.dh
  scalar := w.scalar.scale _
  vector := w.vector.scale _

theorem scaled_residual (hd : 0 < d) :
    ‖(w.scaled d).residual‖ * d = ‖w.residual‖ := by
  have he : (w.scaled d).residual = d⁻¹ • w.residual := by
    simp only [scaled,residual,smul_sub,smul_comm (2:ℝ) d⁻¹]
  rw [he,div_norm _ hd,div_mul_cancel₀ _ hd.ne']

theorem scaled_grad (hd : 0 < d) :
    ‖(w.scaled d).df - (w.scaled d).dh‖ = ‖w.df - w.dh‖ / d := by
  change ‖d⁻¹ • w.df - d⁻¹ • w.dh‖ = _
  rw [← smul_sub,div_norm _ hd]

end Solution

#print axioms Solution.scaled_residual
end
end Bolza.Green
