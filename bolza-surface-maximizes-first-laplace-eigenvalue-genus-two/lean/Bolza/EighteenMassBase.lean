import TrialMass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Integrating the quadratic form of the corrected test functions

The measure is the original area measure, of total mass 4π. Work on
continuous real fields, so all integrals used in the expansion exist.
-/
namespace Bolza.MassField
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2500000

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem int (f : C(X,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def areaInt : C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (int μ f) (int μ g)
  map_smul' c f := by
    change (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ
    rw [integral_const_mul]

theorem mono {f g : C(X,ℝ)} (h : ∀ x, f x ≤ g x) :
    areaInt μ f ≤ areaInt μ g :=
  integral_mono (int μ f) (int μ g) h

theorem nonneg {f : C(X,ℝ)} (h : ∀ x, 0 ≤ f x) : 0 ≤ areaInt μ f :=
  integral_nonneg h

theorem cs (f g : C(X,ℝ)) :
    areaInt μ (f*g) ^ 2 ≤ areaInt μ (f^2) * areaInt μ (g^2) := by
  have h := discrim_le_zero (a := areaInt μ (f^2)) (b := 2 * areaInt μ (f*g))
    (c := areaInt μ (g^2)) (fun t => by
      have z : 0 ≤ areaInt μ ((t*t) • f^2 + (2*t) • (f*g) + g^2) := by
        apply nonneg
        intro x
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
          ContinuousMap.pow_apply, smul_eq_mul]
        linarith only [sq_nonneg (t * f x + g x)]
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
      linarith only [z])
  unfold discrim at h
  linarith only [h]

theorem csBound (f g : C(X,ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : areaInt μ (f^2) ≤ a^2) (v : areaInt μ (g^2) ≤ b^2) :
    -areaInt μ (f*g) ≤ a*b := by
  have pos : 0 ≤ areaInt μ (g^2) :=
    nonneg μ (fun x => by simp only [ContinuousMap.pow_apply]; exact sq_nonneg _)
  have k := (cs μ f g).trans (mul_le_mul u v pos (sq_nonneg _))
  rw [← mul_pow] at k
  exact (neg_le_abs _).trans (abs_le_of_sq_le_sq k (mul_nonneg ha hb))

theorem massCenter (f m : C(X,ℝ)) (vol : areaInt μ 1 = 4 * Real.pi)
    (zero : areaInt μ f = 0) {s : ℝ} (control : ∀ x, |m x - 1| ≤ s) :
    (areaInt μ (m*f))^2 ≤ 4 * Real.pi * s^2 * areaInt μ (f^2) := by
  have dev : areaInt μ ((m-1)^2) ≤ 4 * Real.pi * s^2 := by
    calc
      _ ≤ areaInt μ ((s^2) • (1 : C(X,ℝ))) := by
        apply mono
        intro x
        simp only [ContinuousMap.pow_apply, ContinuousMap.sub_apply,
          ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_one]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (control x) 2
      _ = _ := by rw [map_smul,vol, smul_eq_mul, mul_comm]
  have k := cs μ (m-1) f
  rw [sub_mul, one_mul, map_sub, zero, sub_zero] at k
  exact k.trans (mul_le_mul_of_nonneg_right dev
    (nonneg μ (fun x => by simp only [ContinuousMap.pow_apply]; exact sq_nonneg _)))

def part (J : C(X,X)) (s : ℝ) (f : C(X,ℝ)) := (2:ℝ)⁻¹ • (f + s • f.comp J)

theorem parity (J : C(X,X)) (inv : MeasurePreserving J μ μ)
    (s : ℝ) (f g : C(X,ℝ)) (h : ∀ x, f (J x) = s * f x) :
    areaInt μ (f*g) = areaInt μ (f*part J s g) := by
  have k : areaInt μ ((f*g).comp J) = areaInt μ (f*g) := by
    change (∫ x, (f*g) (J x) ∂μ) = ∫ x, (f*g) x ∂μ
    rw [← integral_map inv.measurable.aemeasurable (f*g).continuous.aestronglyMeasurable,
      inv.map_eq]
  have id : f * part J s g = (2:ℝ)⁻¹ • (f*g + (f*g).comp J) := by
    ext x
    simp only [part,ContinuousMap.comp_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      ContinuousMap.mul_apply,smul_eq_mul,h]
    ring
  rw [id,map_smul,map_add,k,smul_eq_mul]
  ring

theorem integral_zero_of_odd (J : C(X,X)) (inv : MeasurePreserving J μ μ)
    (f : C(X,ℝ)) (h : ∀ x, f (J x) = -f x) :
    areaInt μ f = 0 := by
  have k := parity μ J inv (-1) f 1 (fun x => by rw [h,neg_one_mul])
  have id : part J (-1) 1 = 0 := by ext x; simp [part]
  rw [id,mul_zero,map_zero,mul_one] at k
  exact k

end
end Bolza.MassField
