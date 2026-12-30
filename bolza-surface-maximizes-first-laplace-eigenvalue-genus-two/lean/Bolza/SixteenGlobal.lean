import SixteenCurve
import FifteenGlobal

/-! # Conditional global comparison with derived disk and systole estimates -/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

structure TubeComparison {ρ : Point → ℝ} (m : HyperbolicData ρ) (gap : Moduli → ℝ) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  heat : ThermalQuasimodes (gap Quintic.base.moduli)
  minGap : ∀ i, gap Quintic.base.moduli ≤ heat.lam i
  data : ∀ x, 3.838886 ≤ gap x → Crossing.TubeData x (gap x)
  coeffs : TrialCoefficients (gap Quintic.base.moduli)
  trials : ∀ x r, Deformed m.density x r → 0 < r → r ≤ 0.04 → TrialData coeffs (gap x) r

namespace TubeComparison
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {gap : Moduli → ℝ}
    (a : TubeComparison m gap)

/-- The auxiliary coordinates are only queried above threshold. -/
def comparison : CurveComparison m gap where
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
  data x h := (a.data x h).localData (Crossing.TubeData.threshold h)
  coeffs := a.coeffs
  trials := a.trials

include a

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gap x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gap x - gap Quintic.base.moduli ≤ -0.05887*r^2 :=
  a.comparison.quantitative x high

theorem near (x : Moduli) (high : 3.838886 ≤ gap x) : NearConclusion m gap x :=
  a.comparison.near x high

theorem maximizer (x : Moduli) :
    gap x ≤ gap Quintic.base.moduli ∧ (gap x = gap Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.comparison.maximizer x

#print axioms comparison
#print axioms quantitative
#print axioms near
#print axioms maximizer
end TubeComparison
end
end Bolza.Geo
