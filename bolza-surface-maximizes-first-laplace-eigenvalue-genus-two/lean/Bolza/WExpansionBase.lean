import MomentPair
import EighteenFirstMatrix

/-! # The entries of the first-order compression tensor

The plus direction is the negative quarter turn of the minus direction.
The entries use complex components of the starred gradients. -/
namespace Bolza.Deformation.Expansion
open MeasureTheory Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : Fin 3 → Lp ℂ 2 μ) (r : Fin 3 → Lp ℂ ⊤ μ)

def entry (b : Bool) (i j k : Fin 3) (x : X) :=
  variation (if b then -Complex.I * r i x else r i x) (g j x) (g k x)

def M (b : Bool) (i j k : Fin 3) := ∫ x, entry g r b i j k x ∂μ

theorem entry_integrable (b : Bool) (i j k : Fin 3) :
    Integrable (entry g r b i j k) μ := by
  cases b
  · exact varInt μ (r i) (g j) (g k)
  apply (varInt μ ((-Complex.I) • r i) (g j) (g k)).congr
  filter_upwards [Lp.coeFn_smul (-Complex.I) (r i)] with x e
  rw [e,Pi.smul_apply,smul_eq_mul]
  rfl

theorem M_symm (b : Bool) (i j k : Fin 3) : M g r b i j k = M g r b i k j := by
  unfold M
  apply integral_congr_ae
  filter_upwards with x
  simp only [entry,variation,mul_right_comm _ (g j x) (g k x)]

theorem M_varPair (b : Bool) (i j k : Fin 3) :
    M g r b i j k =
      (varPair μ).apply (if b then (-Complex.I) • r i else r i) (g j) (g k) := by
  cases b
  · rfl
  unfold M
  symm
  change (∫ x, variation (((-Complex.I) • r i : Lp ℂ ⊤ μ) x) (g j x) (g k x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (-Complex.I) (r i)] with x e
  rw [e,Pi.smul_apply,smul_eq_mul]
  rfl

#print axioms entry_integrable
#print axioms M_symm
#print axioms M_varPair
end
end Bolza.Deformation.Expansion
