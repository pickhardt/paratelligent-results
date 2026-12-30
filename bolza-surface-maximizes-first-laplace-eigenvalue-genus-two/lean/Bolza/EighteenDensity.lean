import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the two area measures in one marking -/
namespace Bolza.Deformation
open MeasureTheory Real
noncomputable section
set_option maxHeartbeats 1200000

def margin (t : ℝ) := 1 - 0.287*t^2
def jac (b : ℂ) (u : ℝ) := (1-‖b‖^2) * exp (2*u)

structure Metric {X : Type} [MeasurableSpace X] (μ ν : Measure X) (t : ℝ) where
  total : μ.real Set.univ = 4*π
  bel : X → ℂ
  u : X → ℝ
  op : X → ℝ
  small : ∀ x, ‖bel x‖ ≤ 0.535*t
  curvature : ∀ x, op x + jac (bel x) (u x) = 1
  min : ∃ a, (∀ x, u a ≤ u x) ∧ op a ≤ 0
  max : ∃ a, (∀ x, u x ≤ u a) ∧ 0 ≤ op a
  meas : Measurable (fun x => jac (bel x) (u x))
  area : μ.withDensity (fun x => ENNReal.ofReal (jac (bel x) (u x))) =
    ENNReal.ofReal (4*π) • ν

namespace Metric
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {t : ℝ} (d : Metric μ ν t)

theorem factor (x : X) : margin t ≤ 1-‖d.bel x‖^2 := by
  unfold margin
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (d.small x) 2,sq_nonneg t]

theorem exp_bounds (x : X) : 1 ≤ exp (2*d.u x) ∧ margin t * exp (2*d.u x) ≤ 1 := by
  obtain ⟨a,ha,ma⟩ := d.min
  obtain ⟨b,hb,mb⟩ := d.max
  have ca := d.curvature a
  have cb := d.curvature b
  unfold jac at ca cb
  have e₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha x) (by norm_num : (0:ℝ) ≤ 2))
  have e₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb x) (by norm_num : (0:ℝ) ≤ 2))
  constructor
  · linarith only [ca,ma,e₁,mul_nonneg (sq_nonneg ‖d.bel a‖) (exp_pos (2*d.u a)).le]
  · by_cases h : 0 ≤ margin t
    · exact (mul_le_mul_of_nonneg_left e₂ h).trans
        ((mul_le_mul_of_nonneg_right (d.factor b) (exp_pos _).le).trans (by linarith only [cb,mb]))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (exp_pos _).le).trans zero_le_one

theorem density (ht : 0 < t) (hT : t ≤ 0.04) (x : X) :
    margin t ≤ jac (d.bel x) (d.u x) ∧ margin t * jac (d.bel x) (d.u x) ≤ 1 := by
  have h : 0 ≤ margin t := by
    unfold margin
    linarith only [pow_le_pow_left₀ ht.le hT 2]
  obtain ⟨l,u⟩ := d.exp_bounds x
  unfold jac
  refine ⟨le_trans (d.factor x) (le_mul_of_one_le_right (h.trans (d.factor x)) l),?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ (sq_nonneg _))) h) u

include d in
theorem compare (ht : 0 < t) (hT : t ≤ 0.04) {f : X → ℝ} (nn : ∀ x, 0 ≤ f x)
    (i : Integrable f μ) (j : Integrable f ν) :
    margin t * (∫ x, f x ∂μ) ≤ 4*π * (∫ x, f x ∂ν) ∧
    margin t * (4*π * (∫ x, f x ∂ν)) ≤ ∫ x, f x ∂μ := by
  have h : 0 ≤ margin t := by
    unfold margin
    linarith only [pow_le_pow_left₀ ht.le hT 2]
  let a := fun x => ENNReal.ofReal (jac (d.bel x) (d.u x))
  have m : Measurable a := d.meas.ennreal_ofReal
  have fin : ∀ᵐ x ∂μ, a x < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have cv (x : X) : (a x).toReal = jac (d.bel x) (d.u x) :=
    ENNReal.toReal_ofReal (h.trans (d.density ht hT x).1)
  have jf : Integrable f (μ.withDensity a) := by
    rw [show μ.withDensity a = _ from d.area]
    exact j.smul_measure ENNReal.ofReal_ne_top
  have k := (integrable_withDensity_iff_integrable_smul' m fin).mp jf
  have e := integral_withDensity_eq_integral_toReal_smul m fin f
  rw [show μ.withDensity a = _ from d.area,integral_smul_measure,ENNReal.toReal_ofReal
    (by positivity : 0 ≤ 4*π),smul_eq_mul] at e
  rw [e,← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono (i.const_mul _) k fun x => by
      simp only [smul_eq_mul,cv]
      exact mul_le_mul_of_nonneg_right (d.density ht hT x).1 (nn x)
  · exact integral_mono (k.const_mul _) i fun x => by
      simp only [smul_eq_mul,cv,← mul_assoc]
      exact mul_le_of_le_one_left (nn x) (d.density ht hT x).2

#print axioms compare
end Metric
end
end Bolza.Deformation
