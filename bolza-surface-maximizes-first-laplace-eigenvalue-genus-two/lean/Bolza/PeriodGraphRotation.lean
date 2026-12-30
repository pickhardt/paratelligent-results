import PeriodRiseMonic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Recover the action on cohomology from the actual integrals along
rotated lifts. The four characters depend on the sheet multiplier.
Conjugation determines the action on the final two coordinates. -/
namespace Bolza.PC
open PeriodHodge (Cohom)
open MeasureTheory
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def zeta : ℂ := (1+I)/(Real.sqrt 2 : ℂ)

theorem zeta_sq : zeta^2 = I := by
  have q : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [zeta,div_pow,q,add_sq,Complex.I_sq]
  ring

theorem zeta_ne : zeta ≠ 0 := fun e =>
  Complex.I_ne_zero (by rw [← zeta_sq,e]; norm_num)

theorem zeta_bar : conj zeta = zeta * (-I) := by
  unfold zeta
  rw [map_div₀,map_add,map_one,Complex.conj_I,Complex.conj_ofReal,div_mul_eq_mul_div,
    add_mul,one_mul,mul_neg,Complex.I_mul_I]
  ring

namespace Cycle
variable (γ : Cycle)
def turnX (t : ℝ) := I * γ.x t
def turnY (t : ℝ) := zeta * γ.y t
def pullPeriod (h : ℕ) : ℂ :=
  ∫ t in Set.Ioc (0:ℝ) 1, deriv γ.turnX t * ((γ.turnX t)^h / γ.turnY t)

theorem turn_curve (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (γ.turnY t)^2 = (γ.turnX t)^5 - γ.turnX t := by
  rw [turnY,mul_pow,zeta_sq,γ.equation t ht,turnX,mul_pow,
    show I^5 = I by rw [pow_succ,Complex.I_pow_four,one_mul]]
  ring

theorem pullPeriod_eq (h : ℕ) :
    γ.pullPeriod h = (zeta * I^h) * γ.period h 0 := by
  rw [pullPeriod,period, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have d : deriv γ.turnX t = I * deriv γ.x t :=
    ((γ.diff t (Set.Ioc_subset_Icc_self ht)).hasDerivAt.const_smul I).deriv
  dsimp only
  rw [d,form,alpha,turnX,turnY,mul_pow]
  simp only [Nat.cast_zero,mul_zero,zero_add,zpow_neg_one,zpow_natCast]
  have nz := γ.y_ne t (Set.Ioc_subset_Icc_self ht)
  have a := zeta_ne
  field_simp
  ring_nf
  simp only [zeta_sq]
  ring
end Cycle

def reflect (v : Cohom) : Cohom := (fun i => conj (v.2 i), fun i => conj (v.1 i))

/-- A normalized coordinate frame and an integration map on a marked
cycle basis. The lift acts by pullback on cohomology, commutes with complex
conjugation, and integrates over a path by integrating on its image. -/
structure TurnData (S : ℝ) where
  form : ℕ → Cohom
  scale : ℂ
  size : ‖scale‖^2 = S
  zero : form 0 = (Pi.single 0 scale, 0)
  one : form 1 = (Pi.single 1 scale, 0)
  cycles : Fin 4 → Cycle
  periods : Cohom →ₗ[ℂ] (Fin 4 → ℂ)
  faithful : Function.Injective periods
  reference : ∀ i : Fin 4, periods (form i.val) = Cycle.reference cycles i
  pull : Cohom →ₗ[ℂ] Cohom
  realMap : ∀ v, pull (reflect v) = reflect (pull v)
  natural : ∀ i : Fin 4, periods (pull (form i.val)) = fun j => (cycles j).pullPeriod i.val

namespace TurnData
variable {S : ℝ} (m : TurnData S)

theorem character (h : ℕ) (hh : h < 4) :
    m.pull (m.form h) = (zeta * I^h) • m.form h := by
  apply m.faithful
  rw [m.natural ⟨h,hh⟩,map_smul,m.reference ⟨h,hh⟩]
  funext i
  exact (m.cycles i).pullPeriod_eq h

#print axioms Cycle.pullPeriod_eq
#print axioms character
end TurnData
end
end Bolza.PC
