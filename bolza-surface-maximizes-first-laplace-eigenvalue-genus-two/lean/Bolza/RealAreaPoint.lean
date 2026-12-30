import RealArea
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A concrete measurable space for the compact Bolza curve. The two
affine coordinates distinguish its finite points. The first coordinate
of the encoding distinguishes infinity from the branch point at zero.
The induced Borel structure makes the two sections measurable even
along the cut of the principal square root. -/
namespace Bolza.Geo.SheetArea
open MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
set_option maxHeartbeats 1100000

def coordinates (p : Point) := (p.isNone,abscissa p,ordinate p)

theorem coordinates_injective : Function.Injective coordinates := by
  rintro (_|p) (_|q) h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (Affine.ext (congrArg (fun z => z.2.1) h)
      (congrArg (fun z => z.2.2) h))

def pointSpace : MeasurableSpace Point := MeasurableSpace.comap coordinates inferInstance

attribute [local instance] pointSpace

theorem point_meas : Measurable coordinates := comap_measurable coordinates

theorem pointX : Measurable abscissa := point_meas.snd.fst
theorem pointY : Measurable ordinate := point_meas.snd.snd

theorem singleton (p : Point) : MeasurableSet ({p} : Set Point) := by
  have h := point_meas (measurableSet_singleton (coordinates p))
  have e : coordinates ⁻¹' {coordinates p} = {p} := by
    ext q
    exact coordinates_injective.eq_iff
  exact e ▸ h

theorem infinity : MeasurableSet ({none} : Set Point) := singleton _

theorem point_iff {X : Type} [MeasurableSpace X] {f : X → Point} :
    Measurable f ↔ Measurable (coordinates ∘ f) := by
  constructor
  · exact fun h => point_meas.comp h
  · intro h
    rw [measurable_iff_comap_le]
    change (MeasurableSpace.comap coordinates inferInstance).comap f ≤ _
    rw [MeasurableSpace.comap_comp]
    exact h.comap_le

theorem sheet_meas : Measurable sheet := by
  unfold sheet
  exact (measurable_id.pow_const (5:ℕ) |>.sub measurable_id).pow_const _

theorem section_measurable (b : Bool) : Measurable (sectionAt (Equiv.refl Point) b) := by
  rw [point_iff]
  change Measurable (fun z : ℂ => (false,z,y b z))
  have m : Measurable (y b) := by
    cases b
    · exact sheet_meas.neg
    · exact sheet_meas
  exact measurable_const.prodMk (measurable_id.prodMk m)

/-- The measure ρ dx dy on both sheets, with zero mass at infinity. -/
def measure (ρ : Point → ℝ) : Measure Point :=
  part (Equiv.refl Point) ρ true + part (Equiv.refl Point) ρ false

theorem canonical (ρ : Point → ℝ) (hm : Measurable ρ) (hp : ∀ p, 0 < ρ p) :
    SheetArea (measure ρ) (Equiv.refl Point) ρ where
  section_meas := section_measurable
  measurable := hm
  positive t _ := hp t
  decompose := rfl

#print axioms canonical
#print axioms infinity
end
end Bolza.Geo.SheetArea
