import IIsotropic
import IPositive
import GeoReferencePair

/-! # The classical period pairing in the two affine sheets

The classical input is equality of the period pairing and the integral
of the alternating product. This file deduces the sign, normalization
and positivity used by the genus-two argument. -/
namespace Bolza.Geo.SheetPair
open Complex MeasureTheory PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

def Relation (P : ℂ → ℂ) (f g : Differential) (z w : Ambient) : Prop :=
  ∀ anti : Bool, Integrable (density P f g anti) ∧
    cross z (if anti then bar w else w) = ∫ x, density P f g anti x

variable {P f g : ℂ → ℂ} {z w : Ambient}

theorem Relation.isotropic {F G : Differential} (h : Relation P F G z w) :
    cross z w = 0 := by
  simpa only [Bool.false_eq_true,if_false,zero,integral_zero] using (h false).2

theorem Relation.square (h : Relation P (form f) (form f) z z) :
    cross z (bar z) = -4 * I * ((∫ x, mass P f x : ℝ) : ℂ) :=
  (h true).2.trans (norm_formula P f)

theorem Relation.positive (h : Relation P (form f) (form f) z z) :
    0 ≤ (factor * cross z (bar z)).re := by
  have eq (x : ℝ) : factor * (-4 * I * (x : ℂ)) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) := by
    unfold factor
    push_cast
    have hn : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    linear_combination (-8 * (Real.pi:ℂ) * (x:ℂ)) * I_sq
  rw [h.square,eq,Complex.ofReal_re]
  exact div_nonneg (integral_nonneg_mass P f) (by positivity)

theorem Relation.faithful {a b : ℂ}
    (h : Relation P (form (fun x => a+b*x)) (form (fun x => a+b*x)) z z)
    (fin : {x | P x = 0}.Finite) (hz : z = 0) : a = 0 ∧ b = 0 := by
  have eq := h.square.symm
  rw [hz,map_zero,LinearMap.zero_apply] at eq
  apply SheetPair.faithful fin (mass_integrable _ _ (h true).1)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (by norm_num) I_ne_zero))

#print axioms Relation.faithful
end
end Bolza.Geo.SheetPair
