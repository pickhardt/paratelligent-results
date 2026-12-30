import DiskImage
import DiskNeighborhood

/-! Compactness gives a finite open cover by neighborhoods inside
embedded patches. Equality of the restricted measures on that cover
proves invariance of the entire surface measure. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Set
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

include m in
theorem map (g : Point ≃ Point) (hg : Biholomorphic g) :
    Measure.map g (SheetArea.measure ρ) = SheetArea.measure ρ := by
  choose U hu hx hp ho using m.neighborhood
  have c : (univ : Set base.Curve) ⊆ ⋃ x, basePoint ⁻¹' U x :=
    fun p _ => mem_iUnion.mpr ⟨basePoint p,hx (basePoint p)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => basePoint ⁻¹' U x) ho c
  have e : ⋃ x ∈ (s : Set Point), U x = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    obtain ⟨x,hh⟩ := mem_iUnion.mp (hs (mem_univ (basePoint.symm p)))
    obtain ⟨h,k⟩ := mem_iUnion.mp hh
    have r : basePoint (basePoint.symm p) ∈ U x := k
    rw [Equiv.apply_symm_apply] at r
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨h,r⟩⟩
  refine Measure.ext_of_biUnion_eq_univ s.countable_toSet e ?_
  intro x _
  ext t ht
  rw [Measure.restrict_apply ht,Measure.restrict_apply ht,
    Measure.map_apply (SheetArea.lift_measurable (g := g) fun p => (hg p).1) (ht.inter (hu x))]
  have hi : Biholomorphic g.symm := fun p => ⟨(hg p).2,(hg p).1⟩
  have w : g ⁻¹' (t ∩ U x) = g.symm '' (t ∩ U x) := by
    ext p
    constructor
    · exact fun h => ⟨g p,h,g.symm_apply_apply p⟩
    · rintro ⟨a,ha,rfl⟩
      rwa [mem_preimage,Equiv.apply_symm_apply]
  rw [w]
  exact m.image g.symm hi x (ht.inter (hu x)) (inter_subset_right.trans (hp x))

#print axioms map
end
end Bolza.Geo.HyperbolicData
