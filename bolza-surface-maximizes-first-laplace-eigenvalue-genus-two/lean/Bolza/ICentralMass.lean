import IRiemannCore
import IRegularMeas
import RealRiemann

/-! # From the alternating integral to the metric L² space

For a regular coefficient we first recover integrability on each
sheet by positivity. The factor from the conformal change of frame
then cancels the area density. No bound on the density near a
ramification point is used.
-/
namespace Bolza.Geo.SheetPair
open PC PC.Bilinear MeasureTheory PeriodSym.Curve GeoProducts PeriodHodge
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

variable {f g : Diff} {z w : Ambient} {ρ : Point → ℝ}

theorem Relation.central (h : Relation Quintic.base.f f g z w) :
    Geo.cross z (bar w) = -2 * Complex.I * twoSheets f g := by
  refine (h true).2.trans ?_
  rw [twoSheets,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [density,mix,mix,mul_add]
  rfl

theorem Relation.total (h : Relation Quintic.base.f f f z z) :
    Integrable (fun x => ‖f x (sheet x)‖^2 + ‖f x (-sheet x)‖^2) := by
  refine ((h true).1.im.const_mul (-1/2:ℝ)).congr ?_
  filter_upwards with x
  simp only [density,mix,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change _ = ‖f x (root Quintic.base.f x)‖^2 + ‖f x (-root Quintic.base.f x)‖^2
  simp [-Complex.ofReal_pow]
  ring

theorem Relation.on_sheet (h : Relation Quintic.base.f f f z z) (hf : Regular f)
    (b : Bool) : Integrable (fun x => ‖f x (SheetArea.y b x)‖^2) := by
  have m : Measurable (fun x => f x (SheetArea.y b x)) :=
    (regular_meas hf).comp (SheetArea.section_measurable b)
  apply h.total.mono' (m.norm.pow_const (2:ℕ)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  cases b
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem Relation.finite (h : Relation Quintic.base.f f f z z) (hf : Regular f)
    (d : Density ρ) : MemLp (coefficient ρ f) 2 (SheetArea.measure ρ) := by
  have hm : Measurable (coefficient ρ f) :=
    (regular_meas hf).div (d.meas.sqrt.complex_ofReal)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have each (b : Bool) :
      Integrable (fun p => ‖coefficient ρ f p‖^2) (SheetArea.part (Equiv.refl Point) ρ b) := by
    have fin : ∀ᵐ x : ℂ, SheetArea.weight (Equiv.refl Point) ρ b x < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [SheetArea.part,integrable_map_measure (hm.norm.pow_const (2:ℕ)).aestronglyMeasurable
      (SheetArea.section_measurable b).aemeasurable,
      integrable_withDensity_iff_integrable_smul' (d.sheets.meas b) fin]
    refine (h.on_sheet hf b).congr ?_
    filter_upwards [d.sheets.pos b] with x hx
    let p := SheetArea.sectionAt (Equiv.refl Point) b x
    change ‖f x (SheetArea.y b x)‖^2 = (ENNReal.ofReal (ρ p)).toReal •
      ‖f x (SheetArea.y b x) / (Real.sqrt (ρ p) : ℂ)‖^2
    change 0 < ρ p at hx
    rw [ENNReal.toReal_ofReal hx.le,smul_eq_mul,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt hx.le,
      mul_div_cancel₀ _ hx.ne']
  exact integrable_add_measure.mpr ⟨each true,each false⟩

#print axioms Relation.central
#print axioms Relation.finite
end
end Bolza.Geo.SheetPair
