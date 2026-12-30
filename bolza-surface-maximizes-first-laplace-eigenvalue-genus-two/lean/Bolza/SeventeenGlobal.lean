import SeventeenCurve
import FifteenGlobal

/-! # Global comparison for the variational gaps of the chosen representatives

The gap is computed on each surface from its own measure and atlas.
The remaining period, heat, spectral and deformation inputs are explicit.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

abbrev UniformFamily := (x : Moduli) → Crossing.Uniformized x
def gapOf (M : UniformFamily) (x : Moduli) := (M x).gap

structure UniformComparison {ρ : Point → ℝ} (m : HyperbolicData ρ) (M : UniformFamily) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  heat : ThermalQuasimodes (gapOf M Quintic.base.moduli)
  minGap : ∀ i, gapOf M Quintic.base.moduli ≤ heat.lam i
  data : ∀ x, 3.838886 ≤ gapOf M x → Crossing.SpectralForms (M x)
  coeffs : TrialCoefficients (gapOf M Quintic.base.moduli)
  trials : ∀ x r, Deformed m.density x r → 0 < r → r ≤ 0.04 → TrialData coeffs (gapOf M x) r

namespace UniformComparison
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {M : UniformFamily}
    (a : UniformComparison m M)

/-- The auxiliary coordinates are only queried above threshold. -/
def comparison : CurveComparison m (gapOf M) where
  s := a.s
  k := a.k
  t := a.t
  ex := a.ex
  u := a.u
  H := a.H
  eh := a.eh
  transport := a.transport
  heat := a.heat
  minGap := a.minGap
  data x h := (a.data x h).localData h
  coeffs := a.coeffs
  trials := a.trials

include a

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.05887*r^2 :=
  a.comparison.quantitative x high

theorem near (x : Moduli) (high : 3.838886 ≤ gapOf M x) : NearConclusion m (gapOf M) x :=
  a.comparison.near x high

theorem maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧ (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.comparison.maximizer x

#print axioms comparison
#print axioms quantitative
#print axioms near
#print axioms maximizer
end UniformComparison
end
end Bolza.Geo
