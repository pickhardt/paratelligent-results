import GeoSheets
import GeoProductsUniform

/-! The two measurable sections of the affine double cover are obtained
by either sign of the square root. They coincide on the finite branch
locus, a planar null set. The surface area in these coordinates is the
sum of the two pushforwards of ρ dx dy. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts
open Complex (I)
noncomputable section
set_option maxHeartbeats 1300000

variable {T : Type} [MeasurableSpace T]

namespace SheetArea

def y (b : Bool) (z : ℂ) := if b then sheet z else -sheet z

theorem equation (b : Bool) (z : ℂ) : y b z ^ 2 = P z := by
  cases b <;> simp [y,sheet_sq,P]

def sectionAt (mark : T ≃ Point) (b : Bool) (z : ℂ) : T :=
  mark.symm (some ⟨z,y b z,equation b z⟩)

omit [MeasurableSpace T] in
theorem x_eq (mark : T ≃ Point) (b : Bool) (z : ℂ) :
    abscissa (mark (sectionAt mark b z)) = z := by
  rw [sectionAt,Equiv.apply_symm_apply]; rfl

omit [MeasurableSpace T] in
theorem y_eq (mark : T ≃ Point) (b : Bool) (z : ℂ) :
    ordinate (mark (sectionAt mark b z)) = y b z := by
  rw [sectionAt,Equiv.apply_symm_apply]; rfl

theorem regular_plane : ∀ᵐ z : ℂ, P z ≠ 0 := by
  have point (w : ℂ) : ∀ᵐ z : ℂ, z ≠ w := by rw [ae_iff]; simp
  filter_upwards [point 0,point 1,point (-1),point I,point (-I)] with z a b c d e
  have i : (z-I)*(z+I) = z^2+1 := by rw [mul_comm,← sq_sub_sq,Complex.I_sq]; ring
  have f : P z = z*(z-1)*(z+1)*((z-I)*(z+I)) := by rw [P,i]; ring
  rw [f]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a (sub_ne_zero.mpr b))
    (by intro k; exact c (eq_neg_of_add_eq_zero_left k)))
    (mul_ne_zero (sub_ne_zero.mpr d) (by intro k; exact e (eq_neg_of_add_eq_zero_left k)))

def weight (mark : T ≃ Point) (ρ : T → ℝ) (b : Bool) (z : ℂ) :=
  ENNReal.ofReal (ρ (sectionAt mark b z))

def part (mark : T ≃ Point) (ρ : T → ℝ) (b : Bool) : Measure T :=
  (volume.withDensity (weight mark ρ b)).map (sectionAt mark b)

end SheetArea

/-- The local area element in the unbranched x coordinate is ρ dx dy.
The values assigned to ρ at the branch points and infinity are irrelevant. -/
structure SheetArea (μ : Measure T) (mark : T ≃ Point) (ρ : T → ℝ) : Prop where
  section_meas : ∀ b, Measurable (SheetArea.sectionAt mark b)
  measurable : Measurable ρ
  positive : ∀ t, P (abscissa (mark t)) ≠ 0 → 0 < ρ t
  decompose : μ = SheetArea.part mark ρ true + SheetArea.part mark ρ false

namespace SheetArea
variable {μ : Measure T} {mark : T ≃ Point} {ρ : T → ℝ} (a : SheetArea μ mark ρ)
include a

theorem meas (b : Bool) : Measurable (weight mark ρ b) :=
  (a.measurable.comp (a.section_meas b)).ennreal_ofReal

theorem pos (b : Bool) : ∀ᵐ z : ℂ, 0 < ρ (sectionAt mark b z) := by
  filter_upwards [regular_plane] with z h
  exact a.positive _ (by rw [x_eq]; exact h)

theorem pull {p : T → Prop} (h : ∀ᵐ t ∂μ, p t) (b : Bool) :
    ∀ᵐ z : ℂ, p (sectionAt mark b z) := by
  have hb : ∀ᵐ t ∂part mark ρ b, p t := by
    rw [a.decompose,ae_add_measure_iff] at h
    cases b
    · exact h.2
    · exact h.1
  have k := ae_of_ae_map (a.section_meas b).aemeasurable hb
  rw [ae_withDensity_iff (a.meas b)] at k
  filter_upwards [k,a.pos b] with z hz hn
  exact hz (ENNReal.ofReal_pos.mpr hn).ne'

def weighted (mark : T ≃ Point) (ρ : T → ℝ) (b : Bool) (F : T → ℂ) (z : ℂ) :=
  (weight mark ρ b z).toReal • F (sectionAt mark b z)

theorem on_part (b : Bool) (F : T → ℂ) (h : Integrable F (part mark ρ b)) :
    Integrable (weighted mark ρ b F) ∧
    (∫ t, F t ∂part mark ρ b) = ∫ z, weighted mark ρ b F z := by
  have finite : ∀ᵐ z : ℂ, weight mark ρ b z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' (a.meas b) finite).mp
      (h.comp_aemeasurable (a.section_meas b).aemeasurable)
  · rw [part,integral_map (a.section_meas b).aemeasurable h.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (a.meas b) finite]
    rfl

theorem integral (F : T → ℂ) (h : Integrable F μ) :
    (∫ t, F t ∂μ) = ∫ z, weighted mark ρ true F z + weighted mark ρ false F z := by
  rw [a.decompose] at h ⊢
  obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp h
  obtain ⟨i₁,e₁⟩ := a.on_part true F h₁
  obtain ⟨i₂,e₂⟩ := a.on_part false F h₂
  rw [integral_add_measure h₁ h₂,e₁,e₂,integral_add i₁ i₂]

#print axioms pull
#print axioms integral
end SheetArea
end
end Bolza.Geo
