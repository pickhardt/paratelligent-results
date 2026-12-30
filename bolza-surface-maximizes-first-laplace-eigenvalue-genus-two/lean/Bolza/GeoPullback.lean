import GeoTypes
import GeoWeak

/-! From smooth de Rham periods to the weak Hodge graph. The change
of scale acts simultaneously on both entries of the marking. -/
namespace Bolza.Geo.Structures
open PC PeriodHodge MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A]
    {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} {s : Smooth F.ref U A} {b : GeoProducts.Coeffs μ M}
    (p : Structures F s b) (m : PeriodDisk.Model μ b.bel)

include m in
theorem realize_class (h : H) (hh : ‖h‖ ≤ 0.033)
    (c : Cohom) (hc : c ∈ F.atlas.periods (p.deform h)) :
    ∃ u : U × U, s.closed u ∧ (u.1,M h u.1) = u ∧ κ • F.ref.marking (s.periods u) = c := by
  obtain ⟨z,hz,rfl⟩ := hc
  have z' := (F.fiber (p.deform h).point).hol.smul_mem κ⁻¹ hz
  obtain ⟨u,hu,e,t⟩ := p.realize h (elliptic b m hh) _ z'
  refine ⟨u,hu,identify b h u t,?_⟩
  rw [e,map_smul,map_smul,smul_inv_smul₀ κ_ne]
  rfl

variable [CompleteSpace U]

def pullback :
    ((s.raw F.canonical).smooth.data.surface M b.commute).Pullback (Marked X) X where
  atlas := F.atlas
  deform := p.deform
  base := trivial F.base
  baseBasis := F.basis
  forms h hh c hc := by
    obtain ⟨u,hu,e,t⟩ := p.realize_class m h hh c hc
    refine ⟨u.1,?_⟩
    change ((s.raw F.canonical).smooth.data.surface M b.commute).WeakClosed (u.1,M h u.1) ∧
      ((s.raw F.canonical).smooth.data.surface M b.commute).cohom (u.1,M h u.1) = c
    rw [e]
    exact ⟨s.weak F.canonical M b.commute hu,(s.coordinates F.canonical M b.commute hu).trans t⟩

#print axioms realize_class
#print axioms pullback
#print axioms PeriodHodge.Surface.Pullback.deformation
end
end Bolza.Geo.Structures
