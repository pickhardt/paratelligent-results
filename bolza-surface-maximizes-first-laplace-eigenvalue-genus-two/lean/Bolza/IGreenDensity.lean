import IGreenVelocity
import RealAreaBorel
import EighteenSphereBasis

/-! # Matching disk area and the two-sheet area

The principal square root on each sheet is the same in both models.
After multiplication by 4π the two Jacobian weights agree off the five
finite branch values, a planar null set. The measure equality is valid
on all sets since the relabeling is a Borel equivalence.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic MeasureTheory Crossing
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

private theorem branch (b : Bool) (z : ℂ) :
    basePoint (Stereo.branch base b z) = SheetArea.sectionAt (Equiv.refl Point) b z := by
  change basePoint (base.aff (z,SheetArea.y b z)) = _
  exact basePoint_aff (z,SheetArea.y b z) (SheetArea.equation b z)

variable {ρ : Point → ℝ}

private theorem piece {t : base.Curve → ℂ}
    (density : ∀ x, ordinate (basePoint x) ≠ 0 → 1 / ‖t x‖^2 = ρ (basePoint x)) (b : Bool) :
    ENNReal.ofReal (4*Real.pi) • (Stereo.part t b).map basePoint =
      SheetArea.part (Equiv.refl Point) ρ b := by
  have a : ENNReal.ofReal (4*Real.pi) • Stereo.jacWeight t b
      =ᵐ[volume] SheetArea.weight (Equiv.refl Point) ρ b := by
    filter_upwards [SheetArea.regular_plane] with z hz
    have n : ordinate (basePoint (Stereo.branch base b z)) ≠ 0 := by
      rw [branch]
      change SheetArea.y b z ≠ 0
      intro m
      exact hz (by rw [← SheetArea.equation b z,m]; norm_num)
    have k := density _ n
    rw [branch] at k
    rw [Pi.smul_apply,smul_eq_mul,Stereo.jacWeight,Stereo.weight,SheetArea.weight,← k,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Real.pi)]
    congr 1
    rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : 4*Real.pi ≠ 0)]
  have m : basePoint ∘ Stereo.branch base b = SheetArea.sectionAt (Equiv.refl Point) b :=
    funext (branch b)
  rw [Stereo.part,Measure.map_map SheetArea.basePoint_measurable (Stereo.branch_meas _ _),
    m,← Measure.map_smul,← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    withDensity_congr_ae a,SheetArea.part]

theorem sheets {Y : Quintic} (e : Y = Quintic.base) {t : Y.Curve → ℂ}
    (density : ∀ x, ordinate (pointEquiv e x) ≠ 0 → 1 / ‖t x‖^2 = ρ (pointEquiv e x))
    (s : Set Point) : SheetArea.measure ρ s =
        (ENNReal.ofReal (4*Real.pi) • Stereo.sheetMeasure t : Measure Y.Curve)
          ((pointEquiv e).symm '' s) := by
  subst Y
  have a : Measure.map basePoint (ENNReal.ofReal (4*Real.pi) • Stereo.sheetMeasure t) =
      SheetArea.measure ρ := by
    rw [Measure.map_smul,Stereo.sheetMeasure,Measure.map_add _ _ SheetArea.basePoint_measurable,
      smul_add,piece density,piece density,SheetArea.measure]
  have k : MeasurableEmbedding basePoint := SheetArea.borelEquiv.measurableEmbedding
  rw [← a,k.map_apply]
  congr 1
  change basePoint ⁻¹' s = basePoint.symm '' s
  ext y
  constructor
  · exact fun hy => ⟨basePoint y,hy,basePoint.symm_apply_apply y⟩
  · rintro ⟨x,hx,rfl⟩
    rwa [Set.mem_preimage,Equiv.apply_symm_apply]

#print axioms sheets
end
end Bolza.Geo.SharedDisk
