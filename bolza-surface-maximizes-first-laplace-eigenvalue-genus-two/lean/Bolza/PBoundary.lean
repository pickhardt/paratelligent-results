import PContour
import PLaCircle

/-! # The boundary integral and the coefficient identity

Cauchy's formula removes both the choice of primitive and the choice of
a sufficiently small circle. In the reverse direction we use the
primitive vanishing at the center.
-/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge InfinityChart Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000

theorem MonicContour.basis_residue {B : Fin 4 → Cycle} (M : MonicContour B)
    {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} (h : LocalParameter p q)
    {g : Diff} (hg : Regular g) (b : Series p g) (pole : ∃ k < -1, b.coeff k ≠ 0)
    (i : Fin 2) (a : Series p (monic i.val)) :
    Bilinear.cross (rawPeriods B (monic i.val)) (rawPeriods B g) =
      2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b := by
  obtain ⟨F,u,d,k⟩ := M p q h g hg ⟨b⟩ (b.genuine_iff.mp pole) i
  obtain ⟨r,h₁,h₂⟩ := (k.and (a.circle b u d)).exists
  exact h₁.trans h₂

theorem PoleLaws.contour {a : PeriodFrame} (k : PoleLaws a.hom) : MonicContour a.reference := by
  intro p q hp g hg series _ i
  obtain ⟨b⟩ := series
  obtain ⟨w,hw⟩ := k.deRham p q hp g hg ⟨b⟩
  have ext := hp.monic_extension i
  obtain ⟨u,_⟩ := InfinityChart.taylor ext
  obtain ⟨F,hF,_,dF,_⟩ := u.normalized_primitive ext
  refine ⟨F,hF,dF,?_⟩
  have hz := a.monic_period i
  have eq := k.residue p q hp (monic i.val) g (monic_regular _ (finite_regular i.val)) hg u b ext _ _ hz hw
  rw [a.coords hz,a.coords hw] at eq
  filter_upwards [u.circle b hF dF] with r hr
  exact eq.trans hr.symm

#print axioms MonicContour.basis_residue
#print axioms PoleLaws.contour
end
end Bolza.Geo
