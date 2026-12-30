import RealQuadraticOmega

/-! The tangent space is the real restriction of the complex quadratic
differential space. In the chosen unit frame, conjugation of its
coefficient gives the Beltrami tensor, pointwise on the entire curve.
The three monic products are indexed by the sum of the two exponents. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 130000

def pairIndex (i j : Fin 2) : Fin 3 := ⟨i.val+j.val,by omega⟩

structure Quadratic [MeasurableSpace Point] (μ : Measure Point) (ρ : Point → ℝ)
    (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  positive : ∀ p, 0 < ρ p
  measX : Measurable abscissa
  measY : Measurable ordinate
  measρ : Measurable ρ
  infinity : MeasurableSet ({none} : Set Point)
  rank : Module.finrank ℂ Q = 3
  q : Fin 3 → Q
  value : Point → Q →ₗ[ℂ] ℂ
  multiply : ∀ p i j, value p (q (pairIndex i j)) = rawOmega ρ i p * rawOmega ρ j p
  hermitian : ∀ v w, ⟪v,w⟫_ℂ = ∫ p, conj (value p v) * value p w ∂μ

namespace Quadratic
variable [MeasurableSpace Point] {μ : Measure Point} {ρ : Point → ℝ} {Q : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (a : Quadratic μ ρ Q)

def omega (_ : Quadratic μ ρ Q) := rawOmega ρ
def unit (i : Fin 2) (p : Point) := (κ * PC.Fixed.scale)⁻¹ * a.omega i p

def bel : Q →ₗ[ℝ] Point → ℂ where
  toFun h p := conj (a.value p h)
  map_add' h k := by funext p; rw [map_add,map_add]; rfl
  map_smul' r h := by
    funext p
    simp only [RingHom.id_apply,Pi.smul_apply,← Complex.coe_smul,map_smul,smul_eq_mul,
      map_mul,Complex.conj_ofReal]

def form (_ : Quadratic μ ρ Q) := LinearEquiv.refl ℝ Q

theorem hnorm (h : Q) : (∫ p, ‖a.bel h p‖^2 ∂μ) = ‖h‖^2 := by
  change (∫ p, ‖conj (a.value p h)‖^2 ∂μ) = _
  simp only [Complex.norm_conj]
  exact l2 (f := fun p => a.value p h) (a.hermitian h h)

theorem value_integrable (h : Q) : Integrable (fun p => ‖a.value p h‖^2) μ := by
  apply square_integrable (l2 (f := fun p => a.value p h) (a.hermitian h h))
  rintro rfl
  filter_upwards with p
  rw [map_zero]

theorem omega_measurable (i : Fin 2) : Measurable (a.omega i) :=
  rawOmega_measurable ρ a.measX a.measY a.measρ a.infinity i

theorem omega_regular (i : Fin 2) (p : Point) (hp : P (abscissa p) ≠ 0) :
    a.omega i p = abscissa p ^ i.val / ordinate p / Real.sqrt (ρ p) :=
  rawOmega_regular ρ i p hp

theorem unit_regular (i : Fin 2) (p : Point) (hp : P (abscissa p) ≠ 0) :
    a.unit i p = abscissa p ^ i.val * (κ * PC.Fixed.scale)⁻¹ / ordinate p / Real.sqrt (ρ p) := by
  rw [unit,a.omega_regular i p hp]
  ring

def rr : RiemannRoch Q where
  rank := a.rank
  product i j := a.q (pairIndex i j)
  eval p := (ρ (some p) : ℂ) • a.value (some p)
  multiply := by
    intro p hp i j
    have e : (Real.sqrt (ρ (some p)) : ℂ)^2 = ρ (some p) := by
      exact_mod_cast Real.sq_sqrt (a.positive _).le
    have nz : (ρ (some p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a.positive _).ne'
    rw [LinearMap.smul_apply,smul_eq_mul,a.multiply,rawOmega_regular ρ i (some p) hp,
      rawOmega_regular ρ j (some p) hp,div_mul_div_comm,← sq,e,mul_div_cancel₀ _ nz]
    all_goals rfl

#print axioms rr
#print axioms hnorm
end Quadratic
end
end Bolza.Geo
