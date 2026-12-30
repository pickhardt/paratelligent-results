import PeriodArcOutside
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! On the segment [0,1] the two non-real factors are conjugates.
The remaining square root is positive, so there is no cancellation
in the limiting integral. -/
namespace Bolza.PC.RoundPath
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 420000

private def weight (x : ℝ) : ℝ :=
  Real.exp (Real.log (x+1)/2) * ‖R (x - I)‖^2

private lemma weight_pos (x : ℝ) : 0 < weight x := by
  have nz : R (x-I) ≠ 0 := Complex.exp_ne_zero _
  exact mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr nz) 2)

private lemma weight_cont {x : ℝ} (hx : 0 ≤ x) : ContinuousAt weight x := by
  have s : (x:ℂ)-I ∈ Complex.slitPlane := Or.inr (by simp)
  have a : ContinuousAt (fun y : ℝ => R (y-I)) x :=
    (R_diff s).continuousAt.comp (f := fun y : ℝ => (y:ℂ)-I) (x := x) (by fun_prop)
  have b : ContinuousAt (fun y : ℝ => Real.log (y+1)) x :=
    (continuousAt_id.add continuousAt_const).log (show x + 1 ≠ 0 by linarith)
  exact ((b.div_const 2).rexp).mul (a.norm.pow 2)

private lemma outside_real (h : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    outside h x = ((x^h / weight x : ℝ) : ℂ) := by
  have s : (x:ℂ)-I ∈ Complex.slitPlane := Or.inr (by simp)
  have pair : R (x+I) = conj (R (x-I)) := by
    have e : (x:ℂ)+I = conj ((x:ℂ)-I) := by simp
    rw [e, R, R, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi s), ← Complex.exp_conj]
    rw [map_div₀, ← one_add_one_eq_two, map_add, map_one]
  have real : R (x+1) = (Real.exp (Real.log (x+1)/2) : ℂ) := by
    rw [R, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_log (by linarith)]
    norm_num
  rw [outside, mul_assoc, pair, Complex.mul_conj, Complex.normSq_eq_norm_sq, real, weight]
  push_cast
  rfl

theorem arc_positive (h : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, outside h ((1/2:ℂ) + (Real.cos t:ℂ)/2)) ≠ 0 := by
  let x (t : ℝ) := 1/2 + Real.cos t/2
  have nn (t : ℝ) : 0 ≤ x t := by
    unfold x
    linarith [Real.neg_one_le_cos t]
  have c : Continuous x := by unfold x; fun_prop
  let g (t : ℝ) := (x t)^h / weight (x t)
  have id (t : ℝ) : outside h ((1/2:ℂ) + (Real.cos t:ℂ)/2) = (g t : ℂ) := by
    change _ = ((x t ^ h / weight (x t) : ℝ) : ℂ)
    rw [← outside_real h (nn t)]
    unfold x
    push_cast
    rfl
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (c.continuousAt.pow h).div ((weight_cont (nn t)).comp (f:=x) (x:=t)
      c.continuousAt) (weight_pos _).ne'
  have p : 0 < 2 * Real.pi := by positivity
  have pos : 0 < ∫ t in (0:ℝ)..2*Real.pi, g t := by
    refine intervalIntegral.integral_pos p hg.continuousOn
      (fun t _ => div_nonneg (pow_nonneg (nn t) _) (weight_pos _).le) ⟨0,⟨le_rfl,p.le⟩,?_⟩
    exact div_pos (pow_pos (show 0 < x 0 by norm_num [x]) _) (weight_pos _)
  simp_rw [id]
  rw [intervalIntegral.integral_ofReal]
  exact Complex.ofReal_ne_zero.mpr pos.ne'

#print axioms arc_positive
end
end Bolza.PC.RoundPath
