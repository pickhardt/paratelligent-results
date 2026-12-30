import KFinal
import MSelected
import MBasis
import MRaw
import JCrossing

/-! # The comparison for a disk family in its original frames

The central basis and trace live on the supplied disks. The intermediate
family has a Borel choice of angles and the same marked chart. All three
conclusions are stated for the spectral gaps of the supplied family.
-/
namespace Bolza.Geo
open PeriodSym.Curve Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

theorem CentralBasis.first {D : ChosenDisks} (s : CentralBasis D) :
    s.basis.lam 0 = gapOf (familyOn D) Quintic.base.moduli :=
  Crossing.DiskOps.first (M:=sharedBase D) s.basis.spectralData

theorem CentralBasis.threshold {D : ChosenDisks} (s : CentralBasis D) :
    3.838886 ≤ s.basis.lam 0 := by
  rw [s.first, ← s.gap]
  exact center_threshold s.spectral

namespace GaugeComparison
variable {D : ChosenDisks} (s : CentralBasis D) (o : OrdinaryDisks D)
    (l : RawPeriods (centralDensity D))
    (b : ScalarSpectra D)
include s o l b

theorem maximizer (x : Moduli) :
    gapOf (familyOn D) x ≤ gapOf (familyOn D) Quintic.base.moduli ∧
    (gapOf (familyOn D) x = gapOf (familyOn D) Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  have h := CenteredComparison.maximizer s.spectral (s.ordinary o) (l.transport s.density _) (s.scalar b) x
  simpa only [s.gap] using h

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed (s.original o) x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf (familyOn D) x - gapOf (familyOn D) Quintic.base.moduli ≤ -0.0648*r^2 := by
  have h := CenteredComparison.quantitative s.spectral (s.ordinary o) (l.transport s.density _) (s.scalar b) x
    (by rwa [s.gap])
  obtain ⟨r,hr,small,q,zero,loss⟩ := h
  refine ⟨r,hr,small,q.transfer s.density,zero,?_⟩
  simpa only [s.gap] using loss

theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf (familyOn D) Quintic.base.moduli - gapOf (familyOn D) x ≤ ε) :
    ∃ r : ℝ, Deformed (s.original o) x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) := by
  obtain ⟨r,q,hr,small,bound,zero⟩ := CenteredComparison.near s.spectral (s.ordinary o) (l.transport s.density _) (s.scalar b) x budget
    (by rwa [s.gap,s.gap])

  exact ⟨r,q.transfer s.density,hr,small,bound,zero⟩

/-- Direct comparison of the lowest positive eigenvalues in the supplied bases. -/
theorem first_eigenvalue (x : Moduli)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) := by
  have e : v.lam 0 = gapOf (familyOn D) x :=
    Crossing.DiskOps.first (M:=familyOn D x) v.spectralData
  rw [e,s.first]
  exact maximizer s o l b x

#print axioms CentralBasis.first
#print axioms CentralBasis.threshold
#print axioms first_eigenvalue
#print axioms maximizer
#print axioms quantitative
#print axioms near
end GaugeComparison
end
end Bolza.Geo
