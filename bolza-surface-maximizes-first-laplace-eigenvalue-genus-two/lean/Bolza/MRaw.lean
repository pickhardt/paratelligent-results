import IChosenData
import MDensity
import ICenterMetric

/-! # The period input on the original density

Only the energy statement in the period input refers to the metric.
It depends on the density, which is invariant under the angle choice.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 38000

structure RawPeriods (ρ : Point → ℝ) where
  a : PeriodBasis
  k : PoleLaws a.hom
  ex : DeRhamExact a.hom
  u : ∀ d : Density ρ, Energy d
  H : SurfaceLaw
  eh : ClassicalEhresmann

variable {ρ σ : Point → ℝ} {D : ChosenDisks}

def RawPeriods.transport (l : RawPeriods ρ) (e : σ = ρ) (m : HyperbolicData σ) :
    PeriodSources m := by
  subst σ
  exact ⟨l.a,l.k,l.ex,l.u m.density,l.H,l.eh⟩

theorem RawPeriods.available_iff (m : HyperbolicData ρ) :
    Nonempty (RawPeriods ρ) ↔ Nonempty (PeriodSources m) := by
  constructor
  · rintro ⟨l⟩
    exact ⟨l.transport rfl m⟩
  · rintro ⟨l⟩
    exact ⟨⟨l.a,l.k,l.ex,fun _ => l.u,l.H,l.eh⟩⟩

theorem CentralBasis.original (s : CentralBasis D) (o : OrdinaryDisks D) :
    Density (centralDensity D) :=
  s.density ▸ (center_data s.spectral (s.ordinary o)).density

theorem Deformed.transfer {d : Density ρ} {d' : Density σ} {x : Moduli} {r : ℝ}
    (h : Deformed d x r) (e : ρ = σ) : Deformed d' x r := by
  subst σ
  exact h

#print axioms RawPeriods.available_iff
#print axioms CentralBasis.original
#print axioms Deformed.transfer
end
end Bolza.Geo
