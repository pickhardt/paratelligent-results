import RealQuadratic
import RealAreaPoint

/-! The area measure is the sum of the two plane pushforwards.
Each section is injective because its x coordinate is the identity.
This gives nonatomicity before any tangent space has been constructed. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 800000

namespace SheetArea

theorem nonatomic (ρ : Point → ℝ) : NoAtoms (measure ρ) := by
  constructor
  intro p
  have h (b : Bool) : part (Equiv.refl Point) ρ b {p} = 0 := by
    rw [part,Measure.map_apply (section_measurable b) (singleton p)]
    apply withDensity_absolutelyContinuous
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    change sectionAt (Equiv.refl Point) b x = p at hx
    change sectionAt (Equiv.refl Point) b y = p at hy
    exact congrArg abscissa (hx.trans hy.symm)
  rw [measure,Measure.add_apply,h,h,add_zero]

end SheetArea

/-- Boundedness here is the ordinary compactness bound for the two
continuous pointwise norms, with no numerical constant prescribed. -/
structure ProductMetric (ρ : Point → ℝ) : Prop where
  meas : Measurable ρ
  positive : ∀ p, 0 < ρ p
  area : (SheetArea.measure ρ).real Set.univ = 4*Real.pi
  bounded : ∀ i : Fin 2, ∃ C : ℝ, ∀ p, ‖rawOmega ρ i p‖ ≤ C

namespace ProductMetric
open SheetArea
variable {ρ : Point → ℝ} (a : ProductMetric ρ)
include a

theorem finite : IsFiniteMeasure (measure ρ) := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have t := a.area
  rw [measureReal_def,h,ENNReal.toReal_top] at t
  exact (by positivity : (0:ℝ) < 4*Real.pi).ne t

theorem omega_meas (i : Fin 2) : Measurable (rawOmega ρ i) :=
  rawOmega_measurable ρ pointX pointY a.meas infinity i

theorem product_mem (i j : Fin 2) :
    MemLp (fun p => rawOmega ρ i p * rawOmega ρ j p) 2 (measure ρ) := by
  letI := a.finite
  obtain ⟨A,hA⟩ := a.bounded i
  obtain ⟨B,hB⟩ := a.bounded j
  apply MemLp.of_bound ((a.omega_meas i).mul (a.omega_meas j)).aestronglyMeasurable (A*B)
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_mul (hA p) (hB p) (norm_nonneg _) ((norm_nonneg _).trans (hA p))

#print axioms SheetArea.nonatomic
#print axioms product_mem
end ProductMetric
end
end Bolza.Geo
