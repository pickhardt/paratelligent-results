import SixteenMoments
import Mathlib.Tactic.Ring

/-! # A degree-ten trial function for the Neumann problem

On the rescaled interval [0,1] the curve-length factor in the cylinder
metric is the weight. The mean, second moment and Dirichlet integral
reduce exactly to even moments of that weight.
-/
namespace Bolza.Tube
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

def poly (x : ℝ) := x^2 - 1.1659*x^4 + 0.7675*x^6 - 0.33*x^8 + 0.07*x^10

def slope (x : ℝ) := 2*x - 4.6636*x^3 + 4.605*x^5 - 2.64*x^7 + 0.7*x^9

theorem trial_deriv (x : ℝ) : HasDerivAt poly (slope x) x := by
  have d := hasDerivAt_id' x
  have e := (((((d.pow 2).sub ((d.pow 4).const_mul 1.1659)).add
    ((d.pow 6).const_mul 0.7675)).sub ((d.pow 8).const_mul 0.33)).add
    ((d.pow 10).const_mul 0.07))
  unfold poly slope
  convert e using 1
  norm_num
  ring

theorem slope_cont : Continuous slope := by unfold slope; fun_prop

theorem poly_cont : Continuous poly := by unfold poly; fun_prop

private def Evaluates (f : ℝ → ℝ) (v : ℝ) : Prop :=
  Continuous f ∧ (∫ x in (0:ℝ)..1, f x * weight x) = v

private theorem start (c : ℝ) (n : ℕ) :
    Evaluates (fun x => c*x^n) (c*moment n) := by
  refine ⟨by fun_prop, ?_⟩
  simp only [mul_assoc, intervalIntegral.integral_const_mul, moment]

private theorem Evaluates.add {f : ℝ → ℝ} {v : ℝ} (h : Evaluates f v)
    (c : ℝ) (n : ℕ) :
    Evaluates (fun x => f x + c*x^n) (v + c*moment n) := by
  have g := start c n
  refine ⟨h.1.add g.1, ?_⟩
  simp only [add_mul]
  rw [intervalIntegral.integral_add ((h.1.mul weight_cont).intervalIntegrable _ _)
    ((g.1.mul weight_cont).intervalIntegrable _ _), h.2, g.2]

private theorem Evaluates.change {f : ℝ → ℝ} {v : ℝ} (h : Evaluates f v)
    {g : ℝ → ℝ} {w : ℝ} (he : ∀ x, g x = f x) (hw : v = w) :
    (∫ x in (0:ℝ)..1, g x * weight x) = w := by
  rw [funext he, h.2, hw]

theorem trial_mean : (∫ x in (0:ℝ)..1, poly x * weight x) =
    moment 2 - 1.1659 * moment 4 + 0.7675 * moment 6 - 0.33 * moment 8 +
    0.07 * moment 10 := by
  have h := ((((start 1 2).add (-1.1659) 4).add 0.7675 6).add (-0.33) 8).add 0.07 10
  exact h.change (by intro x; unfold poly; ring) (by ring)

theorem trial_mass : (∫ x in (0:ℝ)..1, poly x^2 * weight x) =
    moment 4 - 2.3318 * moment 6 + 2.89432281 * moment 8 - 2.4496565 * moment 10 +
    1.49855025 * moment 12 - 0.669776 * moment 14 + 0.21635 * moment 16 -
    0.0462 * moment 18 + 0.0049 * moment 20 := by
  have h := ((((start 1 4).add (-2.3318) 6).add 2.89432281 8).add (-2.4496565) 10).add
    1.49855025 12
  have k := (((h.add (-0.669776) 14).add 0.21635 16).add (-0.0462) 18).add 0.0049 20
  exact k.change (by intro x; unfold poly; ring) (by ring)

theorem trial_energy : (∫ x in (0:ℝ)..1, slope x^2 * weight x) =
    4 * moment 2 - 18.6544 * moment 4 + 40.16916496 * moment 6 - 53.511756 * moment 8 +
    48.629833 * moment 10 - 30.84344 * moment 12 + 13.4166 * moment 14 -
    3.696 * moment 16 + 0.49 * moment 18 := by
  have h := ((((start 4 2).add (-18.6544) 4).add 40.16916496 6).add (-53.511756) 8).add
    48.629833 10
  have k := (((h.add (-30.84344) 12).add 13.4166 14).add (-3.696) 16).add 0.49 18
  exact k.change (by intro x; unfold slope; ring) (by ring)

#print axioms trial_mean
#print axioms trial_mass
#print axioms trial_energy
end
end Bolza.Tube
