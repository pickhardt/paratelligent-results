import PBoundary
import PPeSpan
import PFiLinear

/-! # Reduction of the meromorphic bilinear relation to two tests

Both sides depend linearly on the first differential. On the period
side we use its two coordinates in the space of first-kind forms. On
the residue side the same coefficients occur in every Taylor jet.
-/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge InfinityChart Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000

theorem PeriodFrame.residue (u : PeriodFrame) (M : MonicContour u.reference) :
    PoleResidue u.hom := by
  intro p q h f g hf hg a b ha hb z w hz hw
  obtain ⟨c,d,span,e⟩ := u.first_span f ⟨hf,p,q,h,a.first ha⟩ z hz
  obtain ⟨a₀,_⟩ := InfinityChart.taylor (h.monic_extension 0)
  obtain ⟨a₁,_⟩ := InfinityChart.taylor (h.monic_extension 1)
  rw [e,u.coords hw,u.cross_linear,a.linear_residue h a₀ a₁ c d span b]
  have m₀ := M.basis_residue h hg b hb 0 a₀
  have m₁ := M.basis_residue h hg b hb 1 a₁
  norm_num at m₀ m₁
  rw [m₀,m₁]
  ring

theorem PeriodFrame.poleLaws (a : PeriodFrame) (ex : DeRhamExact a.hom)
    (M : MonicContour a.reference) : PoleLaws a.hom :=
  ⟨a.meromorphic ex,(a.residue M).full a.pairing⟩

theorem PeriodFrame.pole_iff (a : PeriodFrame) (ex : DeRhamExact a.hom) :
    PoleLaws a.hom ↔ MonicContour a.reference :=
  ⟨fun k => PoleLaws.contour (a:=a) k,a.poleLaws ex⟩

#print axioms PeriodFrame.residue
#print axioms PeriodFrame.poleLaws
#print axioms PeriodFrame.pole_iff
end
end Bolza.Geo
