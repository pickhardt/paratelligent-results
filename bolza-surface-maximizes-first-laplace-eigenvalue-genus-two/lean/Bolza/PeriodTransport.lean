import PeriodRiseLift
import PeriodPathRead
import PeriodRiseColumn
import PeriodLayerIntegral

/-! Transport from the normalized quintic. A marked family supplies
periods holomorphic over the smooth parameter disk and their values on
local lifts. All bounds and coefficient identities are derived here. -/
namespace Bolza.PC
noncomputable section
open Metric Filter PeriodHodge MeasureTheory
open scoped Topology
set_option maxHeartbeats 1700000

variable {S : ℝ} {m : Monic S} {γ : Fin 4 → Cycle}

structure Family (u : m.Marking γ) (a : Parameters) where
  measured : Fin 2 → ℂ → Fin 4 → ℂ
  variation : (∀ z : ℂ, ‖z‖ ≤ 2 → ∀ x, a.poly z x = 0 → deriv (a.poly z) x ≠ 0) →
    ∀ j, AnalyticOnNhd ℂ (measured j) (closedBall 0 1)
  lift : ∀ j v, ∀ᶠ z : ℂ in 𝓝 0, (γ v).ClosedLift a z →
    measured j z v = ∫ t in Set.Ioc (0:ℝ) 1,
      deriv (γ v).x t * ((γ v).x t ^ j.val) / (γ v).moving a z t
  forms : Fin 2 → Cohom
  endpoint : ∀ j, u.periods (forms j) = measured j 1

namespace Family
variable {u : m.Marking γ} {a : Parameters} (f : Family u a)

theorem germ (j : Fin 2) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ v, HasSum (fun n =>
      halfBin n * (γ v).integral a j.val n * z^n) (f.measured j z v) := by
  rw [Filter.eventually_all]
  intro v
  filter_upwards [f.lift j v, (γ v).lift_near a,
    integral_halfBin ((γ v).form_cont j.val 0) ((γ v).ratio_cont a)] with z hz h k
  rw [hz h.1, h.2 j.val]
  exact k.2

theorem coordinate (j : Fin 2) (h : ℕ) (hh : h < 4) :
    a.C h j.val = Cycle.readPeriod γ u.independent h (u.periods (f.forms j)) := by
  rw [f.endpoint]
  exact (Cycle.transport γ u.independent a h j.val hh j.isLt
    (f.variation (fun z hz x hx => a.regular z x hz hx) j) (f.germ j)).symm

theorem column (j : Fin 2) : m.column a.C j = f.forms j :=
  u.column_eq a.C j (f.forms j) (f.coordinate j)

theorem plane : m.plane a.C = Submodule.span ℂ (Set.range f.forms) :=
  u.plane_eq a.C f.forms f.coordinate

#print axioms coordinate
#print axioms plane
end Family
end
end Bolza.PC
