import MCCut
import Mathlib.MeasureTheory.Integral.Prod

/-! # Surviving normal rays
Parametrize the boundary by a finite arclength measure. At each
boundary point the normal ray is stopped at its first cut time.
Fubini recovers the feet function as the length of a superlevel set. -/
namespace Klein.Primitive.Lifted
open MeasureTheory Real Filter Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {l : ℕ → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {lam b : ℝ} {n : ℕ} {W : Weak lam X}

structure Rays (b : ℝ) where
  length : Measure ℝ
  finite : IsFiniteMeasure length
  mass : length.real univ = b
  stop : ℝ → ℝ
  measurable : Measurable stop

namespace Rays
variable (R : Rays b)

def feet (t : ℝ) := R.length.real {s | t < R.stop s}
def visible := {p : ℝ × ℝ | p.1 < R.stop p.2}
def cylinder := (volume.restrict (Ioc (0:ℝ) 0.9)).prod R.length
def area := (R.cylinder.restrict R.visible).withDensity (fun p => ENNReal.ofReal (cosh p.1))

theorem antitone : Antitone R.feet := by
  letI := R.finite
  exact fun _ _ h => measureReal_mono fun _ k => lt_of_le_of_lt h k

theorem bounds (t : ℝ) : 0 ≤ R.feet t ∧ R.feet t ≤ b := by
  letI := R.finite
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq R.mass⟩

theorem formula (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p, f p.1 ∂R.area) = ∫ t in (0:ℝ)..0.9, R.feet t * (f t * cosh t) := by
  letI := R.finite
  let g := fun t => f t * cosh t
  have h : Integrable g (volume.restrict (Ioc (0:ℝ) 0.9)) :=
    (hf.mul continuous_cosh).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have k : Integrable (fun p => g p.1) R.cylinder := by
    simpa only [mul_one] using h.mul_prod (integrable_const (μ:=R.length) (1:ℝ))
  have v : MeasurableSet R.visible := measurableSet_lt measurable_fst
    (R.measurable.comp measurable_snd)
  have w : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (cosh p.1)) :=
    (continuous_cosh.comp continuous_fst).measurable.ennreal_ofReal
  rw [area,integral_withDensity_eq_integral_toReal_smul w
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun p : ℝ × ℝ => (ENNReal.ofReal (cosh p.1)).toReal • f p.1) =
      fun p => g p.1 := by
    funext p
    rw [ENNReal.toReal_ofReal (cosh_pos _).le,smul_eq_mul,mul_comm]
  rw [e,← integral_indicator v, cylinder, integral_prod _ (k.indicator v),
    intervalIntegral.integral_of_le (by norm_num)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have v' : MeasurableSet {s | t < R.stop s} := measurableSet_lt measurable_const R.measurable
  exact (integral_indicator_const (μ:=R.length) (g t) v').trans (smul_eq_mul _ _)

#print axioms formula
end Rays
end
end Klein.Primitive.Lifted
