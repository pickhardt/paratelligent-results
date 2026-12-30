import FifteenLocalization
import FourteenGlobal

/-! # Genus two, conditional global comparison

Each high-gap competitor supplies a compactified quintic, its jets
and the analytic data in LocalData. The spectral estimates and the
projective chart are constructed from that same representative.
The geometry of periods, the central heat comparison and the
variational trial data remain explicit parameters.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

structure CurveComparison {ρ : Point → ℝ} (m : HyperbolicData ρ) (gap : Moduli → ℝ) where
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
  data : ∀ x, 3.838886 ≤ gap x → Crossing.LocalData x (gap x)
  coeffs : TrialCoefficients (gap Quintic.base.moduli)
  trials : ∀ x r, Deformed m.density x r → 0 < r → r ≤ 0.04 → TrialData coeffs (gap x) r

namespace CurveComparison
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {gap : Moduli → ℝ}
    (a : CurveComparison m gap)

/-- The auxiliary coordinates are only queried above threshold. -/
def comparison : Comparison m gap where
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
  M x := if h : 3.838886 ≤ gap x then (a.data x h).P.H 0 else 0
  g x := if h : 3.838886 ≤ gap x then (a.data x h).P.third else 0
  f x := if h : 3.838886 ≤ gap x then (a.data x h).P.fifth else 0
  spectral x h := by
    simp only [dif_pos h]
    exact (a.data x h).expansion.spectral
  chart x h := by
    simp only [dif_pos h]
    exact (a.data x h).chart h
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
end CurveComparison
end
end Bolza.Geo
