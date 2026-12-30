import NOrth
import NPair

/-! # The one-form Hodge decomposition used by the period comparison

A vector perpendicular to both exact derivatives and monic forms vanishes.
This gives density in the measured coframe. The rank and wedge statements
in the same coframe complete the Hodge data.
-/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Metric Filter Topology Quasi.Surface
open Crossing Crossing.DiskOps
open scoped InnerProductSpace ContDiff
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 780000
set_option maxRecDepth 31000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] [CompactSpace X]
    {p : X → ℂ → X} (c : Tube.Centered p) {ν : Measure X} [IsProbabilityMeasure ν]
    (j : X ≃ Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (charts : ∀ x, Disk.Chart ν (p x))
    (mp : MeasurePreserving j (Quasi.Surface.area ν) (SheetArea.measure ρ))
    (emb : MeasurableEmbedding j)
    (sys : PeriodDisk.BolzaSystole p)
include c cov meas charts mp emb sys

theorem weak_classification (d : Density ρ)
    (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))
    (f : Forms ρ) (h : ∀ w : functions, ⟪f,del ρ mem w⟫_ℂ = 0) : f ∈ d.space := by
  apply m.weak_one c j cov meas charts mp emb sys d f
  intro g hg
  obtain ⟨w,rfl⟩ := m.scalar_lift c j cov hg
  rw [m.derivative_pair c j cov mp mem,h,mul_zero]

theorem hodge_of_disks (d : Density ρ)
    (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ)) :
    SmoothHodge d (del ρ mem) := by
  have h := d.dense_of_orthogonal _ (m.weak_classification c j cov meas charts mp emb sys d mem)
  exact ⟨d.space,_,d.rank,d.mode_mem,m.derivative_wedge c j cov meas charts mp mem d,
    h,fun _ hx => hx⟩

theorem energy_of_disks : Energy m.density := by
  have mem := m.derivative_finite c j cov meas mp emb
  exact ⟨mem,m.hodge_of_disks c j cov meas charts mp emb sys m.density mem⟩

#print axioms weak_classification
#print axioms hodge_of_disks
#print axioms energy_of_disks
end
end Bolza.Geo.HyperbolicData
