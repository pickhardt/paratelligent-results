import RealTangent
import RealExactVisit
import RealIntegrals

/-! Evaluating the two harmonic modes along a cycle cancels the unit
frame factors pointwise. No continuity of the frame density is needed
for the resulting integrals. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts PC MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

def line (ρ : Point → ℝ) (v : Cycle) (α : TangentForm) : ℂ :=
  ∫ t in Set.Ioc (0:ℝ) 1, α (visit v t) (speed ρ v t)

variable (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p) (v : Cycle)

include hp in
theorem along_cycle (x : Weights) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    oneForm ρ x (visit v t) * speed ρ v t =
      x 0 * v.form 0 0 t + x 1 * v.form 1 0 t := by
  have hn : (Real.sqrt (ρ (visit v t)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp _)).ne'
  have value (j : Fin 2) :
      rawOmega ρ j (visit v t) * speed ρ v t = v.form j.val 0 t := by
    rw [rawOmega_regular _ _ _ (visit_regular v t ht),visit_x v t ht,visit_y v t ht,
      speed,← mul_assoc,div_mul_cancel₀ _ hn]
    simp only [Cycle.form,alpha,Nat.cast_zero,mul_zero,zero_add,zpow_neg_one,zpow_natCast,
      div_eq_mul_inv]
    rw [mul_comm]
  rw [oneForm,add_mul,mul_assoc,mul_assoc,value,value]
  rfl

def cycleModes (v : Cycle) (x y : Weights) (t : ℝ) :=
  (x 0 * v.form 0 0 t + x 1 * v.form 1 0 t) +
    conj (y 0 * v.form 0 0 t + y 1 * v.form 1 0 t)

theorem cycleModes_int (x y : Weights) :
    IntegrableOn (cycleModes v x y) (Set.Ioc (0:ℝ) 1) := by
  have h (z : Weights) := (Integrable.const_mul (v.form_int 0 0).1 (z 0)).add
    (Integrable.const_mul (v.form_int 1 0).1 (z 1))
  exact (h x).add (Complex.conjCLE.toContinuousLinearMap.integrable_comp (h y))

include hp in
theorem line_decompose (α : TangentForm) (w : functions) (x y : Weights)
    (e : ∀ p, P (abscissa p) ≠ 0 → ∀ z, α p z = expandForm ρ w x y p z) :
    line ρ v α = ∫ t in Set.Ioc (0:ℝ) 1,
      dw ρ w (visit v t) (speed ρ v t) + cycleModes v x y t := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have h := Set.Ioc_subset_Icc_self ht
  simp only [cycleModes]
  rw [e _ (visit_regular v t h),expandForm,← map_mul,along_cycle ρ hp v x t h,
    along_cycle ρ hp v y t h,add_assoc]

#print axioms line_decompose
#print axioms cycleModes_int
end
end Bolza.Geo
