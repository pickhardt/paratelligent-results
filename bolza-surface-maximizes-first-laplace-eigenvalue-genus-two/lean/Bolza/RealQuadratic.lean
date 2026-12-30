import RealQuadraticCore
import Mathlib.MeasureTheory.Function.L2Space

/-! Measurability follows from the expansion in the three products,
including their values at ramification points. For the area integral
only the regular affine formula survives. -/
namespace Bolza.Geo.Quadratic
open MeasureTheory PeriodSym.Curve GeoProducts
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1100000
variable [MeasurableSpace Point] {μ : Measure Point} {ρ : Point → ℝ} {Q : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (a : Quadratic μ ρ Q)

theorem product_measurable (i j : Fin 2) :
    Measurable (fun p => a.value p (a.rr.product i j)) := by
  change Measurable (fun p => a.value p (a.q (pairIndex i j)))
  simp_rw [a.multiply]
  exact (a.omega_measurable i).mul (a.omega_measurable j)

theorem value_measurable (h : Q) : Measurable (fun p => a.value p h) := by
  let c := a.rr.pencil h
  have e : a.rr.synth c = h := a.rr.pencil.symm_apply_apply h
  rw [← e]
  change Measurable (fun p => a.value p
    (c 0 • a.rr.product 0 0 + c 1 • a.rr.product 0 1 + c 2 • a.rr.product 1 1))
  simp only [map_add,map_smul,smul_eq_mul]
  exact (((a.product_measurable 0 0).const_mul _).add
    ((a.product_measurable 0 1).const_mul _)).add ((a.product_measurable 1 1).const_mul _)

theorem measurable (h : Q) : AEStronglyMeasurable (a.bel h) μ :=
  Complex.continuous_conj.comp_aestronglyMeasurable (a.value_measurable h).aestronglyMeasurable

theorem memLp (h : Q) : MemLp (fun p => a.value p h) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (a.value_measurable h).aestronglyMeasurable).mpr
    (a.value_integrable h)

theorem omega_memLp [IsFiniteMeasure μ] (i : Fin 2) : MemLp (a.omega i) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (a.omega_measurable i).aestronglyMeasurable).mpr
  apply ((a.memLp (a.q (pairIndex i i))).integrable (by norm_num)).norm.congr
  filter_upwards with p
  change ‖a.value p (a.q (pairIndex i i))‖ = ‖rawOmega ρ i p‖^2
  rw [a.multiply,norm_mul,sq]

theorem unit_memLp [IsFiniteMeasure μ] (i : Fin 2) : MemLp (a.unit i) 2 μ :=
  (a.omega_memLp i).const_mul _

def raw [IsFiniteMeasure μ] (i : Fin 2) : Lp ℂ 2 μ :=
  (a.omega_memLp i).toLp (a.omega i)

theorem raw_ae [IsFiniteMeasure μ] (i : Fin 2) :
    ∀ᵐ p ∂μ, a.raw i p = rawOmega ρ i p := (a.omega_memLp i).coeFn_toLp

theorem affine_value (q : Q) (p : Point) (hp : P (abscissa p) ≠ 0) :
    a.rr.atPoint p q / ρ p = a.value p q := by
  cases p with
  | none => simp [P,abscissa] at hp
  | some r =>
    change (ρ (some r) : ℂ) * a.value (some r) q / ρ (some r) = _
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (a.positive _).ne')

variable [NoAtoms μ]

theorem raw_regular [IsFiniteMeasure μ] (i : Fin 2) :
    ∀ᵐ p ∂μ, a.raw i p = abscissa p ^ i.val / ordinate p / Real.sqrt (ρ p) := by
  filter_upwards [regular_full μ (Equiv.refl Point),a.raw_ae i] with p hp he
  exact he.trans (rawOmega_regular ρ i p hp)

theorem harmonic (h : Q) :
    ∀ᵐ p ∂μ, a.bel h p = conj (a.rr.atPoint p (a.form h) / ρ p) := by
  filter_upwards [regular_full μ (Equiv.refl Point)] with p hp
  rw [a.affine_value _ p hp]
  rfl

theorem quadratic (q r : Q) : ⟪q,r⟫_ℂ = ∫ p,
    conj (a.rr.atPoint p q / ρ p) * (a.rr.atPoint p r / ρ p) ∂μ := by
  rw [a.hermitian]
  apply integral_congr_ae
  filter_upwards [regular_full μ (Equiv.refl Point)] with p hp
  rw [a.affine_value q p hp,a.affine_value r p hp]

theorem monic (i : Fin 2) : ∀ᵐ p ∂μ, a.unit i p =
    abscissa p ^ i.val * (κ * PC.Fixed.scale)⁻¹ / ordinate p / Real.sqrt (ρ p) := by
  filter_upwards [regular_full μ (Equiv.refl Point)] with p hp
  exact a.unit_regular i p hp

#print axioms measurable
#print axioms unit_memLp
#print axioms quadratic
end
end Bolza.Geo.Quadratic
