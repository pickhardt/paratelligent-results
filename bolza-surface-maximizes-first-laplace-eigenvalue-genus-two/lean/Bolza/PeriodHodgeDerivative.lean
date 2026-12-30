import Period
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The linear period map is the actual Fréchet derivative at the
origin. Keeping both powers of the deformation size in the column
estimate gives a quadratic remainder throughout the closed ball. -/
namespace Bolza.PeriodCore
noncomputable section
set_option maxHeartbeats 1600000
open Filter Topology
variable {H U V Y : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace U] (p : PeriodCore H U V Y)

theorem quadratic_column {h : H} (hh : ‖h‖ ≤ 0.033) (i : Fin 2) :
    ‖p.col i (p.R h)‖ ≤ 0.30825 * ‖h‖^2 := by
  obtain ⟨x,e⟩ := p.solution hh i
  have hp : 0 ≤ 0.55 * ‖h‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  have a : ‖x - p.eta i‖ ≤ 0.55 * ‖h‖ * 1.019 := by
    rw [sub_eq_of_eq_add' e]
    exact ((p.boundT _).trans (p.mult h x)).trans
      (mul_le_mul_of_nonneg_left (p.correction hh e).1 hp)
  rw [p.remainderColumn hh e]
  refine ((p.boundP _).trans (p.mult h (x-p.eta i))).trans ?_
  refine (mul_le_mul_of_nonneg_left a hp).trans ?_
  nlinarith only [sq_nonneg ‖h‖]

theorem quadratic_sharp {h : H} (hh : ‖h‖ ≤ 0.033) :
    ‖p.R h‖ ≤ 0.436 * ‖h‖^2 := by
  have b (i : Fin 2) : ‖p.col i (p.R h)‖^2 ≤ (0.30825 * ‖h‖^2)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (p.quadratic_column hh i) _
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (sq_nonneg _))
  rw [p.frob]
  refine (add_le_add (b 0) (b 1)).trans ?_
  nlinarith only [sq_nonneg (‖h‖^2)]

theorem quadratic {h : H} (hh : ‖h‖ ≤ 0.033) :
    ‖p.R h‖ ≤ 0.437 * ‖h‖^2 :=
  (p.quadratic_sharp hh).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem at_zero : p.F 0 = 0 := by
  have b := p.quadratic (h := 0) (by norm_num)
  simpa [R] using b

theorem derivative [FiniteDimensional ℝ H] :
    HasFDerivAt p.F (LinearMap.toContinuousLinearMap p.L) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:H) (show 0 < min c 0.033 from
    lt_min hc (by norm_num))] with h hh
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hh
  change ‖p.F (0+h) - p.F 0 - p.L h‖ ≤ c * ‖h‖
  rw [zero_add,p.at_zero,sub_zero]
  refine (p.quadratic hh.2.le).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh.1,hc]) (norm_nonneg _)

#print axioms quadratic
#print axioms at_zero
#print axioms derivative
end
end Bolza.PeriodCore
