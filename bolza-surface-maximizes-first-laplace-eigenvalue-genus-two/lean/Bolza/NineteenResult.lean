import NineteenData
import NineteenLink
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
variable {B : Crossing.Uniformized Quintic.base.moduli}
/-! # The global comparison with a single set of scalar fields

The equality in FromCentral requires the deformation to use the samples
built from this surface's normalized spectral projections. -/
def OtherFields (q : Crossing.SurfaceCentral B) : Type 1 := Deformation.Companions q.values
def withProjections (q : Crossing.SurfaceCentral B) (c : OtherFields q) : Deformation.Samples :=
  Deformation.Companions.samples (f:=q.values) c
def FromCentral (B : Crossing.Uniformized Quintic.base.moduli) (s : Deformation.Samples) : Prop :=
  ∃ (q : Crossing.SurfaceCentral B) (c : OtherFields q), withProjections q c = s
structure SurfaceComparison {ρ : Point → ℝ} (m : HyperbolicData ρ) (M : UniformFamily) where
  trial : Deformation.Samples
  cert : FromCentral (M Quintic.base.moduli) trial
  data : ComparisonData m M trial

namespace SurfaceComparison
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {M : UniformFamily}
    (a : SurfaceComparison m M)
include a

theorem tight : |gapOf M Quintic.base.moduli - Bolza.center| ≤ 0.000000464 := by
  obtain ⟨q,_,_⟩ := a.cert
  exact q.tight

theorem center : 3.838886 ≤ gapOf M Quintic.base.moduli ∧
    gapOf M Quintic.base.moduli ≤ 3.838889 := by
  obtain ⟨q,_,_⟩ := a.cert
  exact q.enclosure

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.06367*r^2 :=
  a.data.quantitative a.center x high

theorem maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.data.maximizer a.center x

#print axioms tight
#print axioms center
#print axioms quantitative
#print axioms maximizer
end SurfaceComparison
end
end Bolza.Geo
