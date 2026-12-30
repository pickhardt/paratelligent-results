import RQuotBase

/-! The Hausdorff matrix model has the projective quotient topology,
independently of any identification with the cut surface. The compact
set of normalized representatives surjects onto the curve. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

namespace Projectivization
open _root_.Metric

def normOne : Set Triple := _root_.Metric.sphere 0 1 ∩ {p : Triple | klein p = 0}

theorem compact_normOne : IsCompact normOne := by
  have c : Continuous klein := by unfold klein;fun_prop
  exact (isCompact_sphere _ _).inter_right (isClosed_eq c continuous_const)

def forget : normOne → {p : Triple // Cone p} :=
  fun p => ⟨p.val, fun h => by
    have v : dist p.val 0 = 1 := p.property.1
    rw [h,dist_self] at v
    exact zero_ne_one v,p.property.2⟩

theorem forget_cont : Continuous forget := continuous_subtype_val.subtype_mk _

def proj (p : {p : Triple // Cone p}) := ofCone p.val p.property

theorem proj_cont : Continuous proj :=
  continuous_ofCone (f := fun p : {p : Triple // Cone p} => p.val)
    (fun i => (continuous_apply i).comp continuous_subtype_val) (fun p => p.property)

theorem surj : Function.Surjective (proj ∘ forget) := by
  rintro ⟨_,p,h,rfl⟩
  let a : ℂ := (↑‖p‖)⁻¹
  have hpn := norm_ne_zero_iff.mpr h.1
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hpn)
  have ne : ‖a • p‖ = 1 := by
    rw [norm_smul,show a = (↑‖p‖ : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg p),inv_mul_cancel₀ hpn]
  have v : a • p ∈ normOne := by
    refine ⟨?_,?_⟩
    · simpa only [mem_sphere,dist_zero_right] using ne
    · show klein (a • p) = 0
      rw [klein_smul,h.2,mul_zero]
  refine ⟨⟨_,v⟩,?_⟩
  exact (ofCone_eq (forget ⟨_,v⟩).property h).mpr ⟨a,ha,rfl⟩

theorem quotient : IsQuotientMap proj := by
  letI := isCompact_iff_compactSpace.mp compact_normOne
  have c := proj_cont.comp forget_cont
  exact IsQuotientMap.of_comp forget_cont proj_cont (c.isClosedMap.isQuotientMap c surj)

def curve : Quotient (Setoid.ker proj) ≃ₜ KleinCurve :=
  IsQuotientMap.homeomorph (f:=⟨proj,proj_cont⟩) quotient

theorem curve_mk (p : {p : Triple // Cone p}) : curve (Quotient.mk _ p) = proj p := rfl

theorem compact : CompactSpace KleinCurve := by
  letI := isCompact_iff_compactSpace.mp compact_normOne
  exact ⟨(Set.range_eq_univ.mpr surj) ▸ isCompact_range (proj_cont.comp forget_cont)⟩

#print axioms curve
#print axioms compact
end Projectivization
end
end Klein.Stability.Tiles.Triangulation
