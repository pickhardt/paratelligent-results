import RealQuadraticBasis

/-! Every element of the L² span has a unique polynomial expression.
Evaluating this expression gives a distinguished representative at every
point, including the six ramification points. Its L² class is the original
element, so the metric is inherited directly from the ambient space. -/
namespace Bolza.Geo.ProductMetric
open MeasureTheory PeriodSym.Curve GeoProducts SheetArea
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1000000
variable {ρ : Point → ℝ} (a : ProductMetric ρ)

def value (p : Point) : a.Q →ₗ[ℂ] ℂ :=
  (evaluate ρ p).comp a.basis.symm.toLinearMap

def product (k : Fin 3) : a.Q := a.basis (Pi.single k 1)

theorem value_ae (h : a.Q) : ∀ᵐ p ∂measure ρ, h.val p = a.value p h := by
  have e := a.synth_ae (a.basis.symm h)
  rw [a.basis_eq] at e
  exact e

theorem multiply (p : Point) (i j : Fin 2) :
    a.value p (a.product (pairIndex i j)) = rawOmega ρ i p * rawOmega ρ j p := by
  change evaluate ρ p (a.basis.symm (a.basis (Pi.single (pairIndex i j) 1))) = _
  rw [a.basis.symm_apply_apply]
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [evaluate,pairIndex,Pi.single_apply]
  ring

theorem inner (v w : a.Q) :
    ⟪v,w⟫_ℂ = ∫ p, conj (a.value p v) * a.value p w ∂measure ρ := by
  change ⟪v.val,w.val⟫_ℂ = _
  rw [RealL2.metric]
  apply integral_congr_ae
  filter_upwards [a.value_ae v,a.value_ae w] with p hv hw
  rw [hv,hw]

def quadratic : Quadratic (measure ρ) ρ a.Q where
  positive := a.positive
  measX := pointX
  measY := pointY
  measρ := a.meas
  infinity := infinity
  rank := a.rank
  q := a.product
  value := a.value
  multiply := a.multiply
  hermitian := a.inner

#print axioms quadratic
end
end Bolza.Geo.ProductMetric
