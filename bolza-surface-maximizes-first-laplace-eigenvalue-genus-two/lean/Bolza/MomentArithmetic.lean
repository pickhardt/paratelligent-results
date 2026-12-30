import MomentErrors

/-! # Strict room for the projection errors in each gradient norm -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

theorem trace_bound (a N r E M b c : ℝ)
    (trace : a = E / r^2) (equal : a = N*b^2)
    (hp : 0 < N) (hr : 0 < r) (he : E ≤ M)
    (hc : 0 ≤ c) (check : M ≤ N*c^2*r^2) : b ≤ c := by
  have p : 0 < r^2 := by positivity
  have step : N*b^2 ≤ N*c^2 := by
    rw [← equal,trace]
    exact (div_le_iff₀ p).mpr (he.trans check)
  exact le_of_sq_le_sq (le_of_mul_le_mul_left step hp) hc

theorem first_bound {a b : ℝ} (trace : a = Cub.I 1 / Cub.actual.f^2)
    (equal : a = 3*b^2) (he : Cub.I 1 ≤ 1.77154) (hf : 0.39220 ≤ Cub.actual.f) :
    b ≤ 1.97 := by
  apply trace_bound a 3 Cub.actual.f (Cub.I 1) 1.77154 b 1.97 trace equal
    (by norm_num) (by linarith only [hf]) he (by norm_num)
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.39220) hf 2]

theorem second_bound {a b : ℝ} (trace : a = Cub.I 4 / Cub.actual.h^2)
    (equal : a = 2*b^2) (he : Cub.I 4 ≤ 11.39317) (hf : 0.83098 ≤ Cub.actual.h) :
    b ≤ 2.9 := by
  apply trace_bound a 2 Cub.actual.h (Cub.I 4) 11.39317 b 2.9 trace equal
    (by norm_num) (by linarith only [hf]) he (by norm_num)
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.83098) hf 2]

#print axioms first_bound
#print axioms second_bound
end
end Bolza.Moment
