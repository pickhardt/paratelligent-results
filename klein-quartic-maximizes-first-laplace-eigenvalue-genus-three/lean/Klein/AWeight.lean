import HFModes
import HTrace

/-! Both collar bounds follow from integration of nonnegative surface
energy in the Fermi chart. The Jacobian is cosh r. For a quadratic
differential the squared norm contributes another factor sech⁴ r. -/
namespace Klein.Core.Cylinder
open Real MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def weighted (D : ℝ → ℝ) (r : ℝ) := cosh r * D r

/-- One circle integral of a nonnegative surface density. -/
structure Slices (E : ℝ) (D : ℝ → ℝ) : Prop where
  regular : IntervalIntegrable (weighted D) volume (-1.48) 1.48
  bound : (∫ r in (-1.48:ℝ)..1.48, weighted D r) ≤ E

/-- A single integral formula is enough for the Parseval estimate. -/
def toModes {L t : ℝ} {X Y : ℝ → ℝ} {D : ℝ → ℝ} (area : Slices (t^2) D)
    (c : ℤ → ℂ) (density : ℝ → ℝ) (reg : Continuous density)
    (zero : D 0 = energy L X Y)
    (scale : ∀ r ∈ Icc (-1.48:ℝ) 1.48, density r = cosh r^4 * D r)
    (parseval : ∀ r ∈ Icc (-1.48:ℝ) 1.48, HasSum
      (fun k : ℤ => ‖c k‖^2 * exp ((-4*π*k/L) * arctan (sinh r))) (density r)) :
    Modes t L X Y where
  coeff := c
  density := density
  regular := reg
  core := by rw [scale 0 (by constructor <;> norm_num), cosh_zero, one_pow, one_mul, zero]
  parseval := parseval
  area := by
    apply le_trans _ area.bound
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (-1.48:ℝ) ≤ 1.48)] at hr
    dsimp only
    rw [scale r hr, modeWeight, weighted]
    field_simp [(cosh_pos r).ne']
    ring

open Source in
theorem halves {L E m : ℝ} {D : ℝ → ℝ} (area : Slices E D)
    (hL : 0 ≤ L) (p q : Half m)
    (up : ∀ᵐ r ∂volume.restrict I, p.H r ≤ L * weighted D r)
    (down : ∀ᵐ r ∂volume.restrict I, q.H r ≤ L * weighted D (-r)) :
    (∫ r in I, p.H r) + (∫ r in I, q.H r) ≤ L * E := by
  have u : IntervalIntegrable (weighted D) volume 0 w :=
    area.regular.mono_set (by
      rw [uIcc_of_le (by norm_num [w] : (0:ℝ) ≤ w),
        uIcc_of_le (by norm_num : (-1.48:ℝ) ≤ 1.48)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have v : IntervalIntegrable (weighted D) volume (-w) 0 :=
    area.regular.mono_set (by
      rw [uIcc_of_le (by norm_num [w] : -w ≤ 0),
        uIcc_of_le (by norm_num : (-1.48:ℝ) ≤ 1.48)]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have a : IntegrableOn (weighted D) I := by
    rw [I, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num [w] : (0:ℝ) ≤ w)]
    exact u
  have b : IntegrableOn (fun r => weighted D (-r)) I := by
    rw [I, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num [w] : (0:ℝ) ≤ w)]
    simpa using IntervalIntegrable.iff_comp_neg.mp v.symm
  apply le_trans (add_le_add (integral_mono_ae p.iH (a.const_mul L) up)
    (integral_mono_ae q.iH (b.const_mul L) down))
  rw [integral_const_mul, integral_const_mul, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [I, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num [w] : 0 ≤ w), ← intervalIntegral.integral_of_le
    (by norm_num [w] : 0 ≤ w), intervalIntegral.integral_comp_neg, neg_zero,
    add_comm, intervalIntegral.integral_add_adjacent_intervals v u]
  exact area.bound

#print axioms toModes
#print axioms halves
end
end Klein.Core.Cylinder
