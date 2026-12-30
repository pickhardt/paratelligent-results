import NHodge
import MExact

/-! # Orthogonal splitting for the single marked Bolza curve

The derivative part is the Hilbert space closure of the smooth derivatives.
The projection onto the monic modes is unique. No period or spectral
hypothesis enters this result.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Metric Filter Topology Quasi Quasi.Surface
open Crossing Crossing.DiskOps Poincare.Center
open scoped InnerProductSpace ContDiff Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 850000
set_option maxRecDepth 33000

variable {ρ : Point → ℝ}

def Splits (d : Density ρ) (u : Energy d) : Prop :=
  let R := LinearMap.range (del ρ u.finite)
  Rᗮ = d.space ∧ R.topologicalClosure = d.spaceᗮ ∧ IsCompl d.space R.topologicalClosure ∧
    ∀ f : Forms ρ, ∃! y : d.space, f - y.val ∈ R.topologicalClosure

namespace HyperbolicData
variable (m : HyperbolicData ρ)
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

theorem splits_of_disks :
    ∃ u : Energy m.density, Splits m.density u := by
  let d := m.density
  let u := m.energy_of_disks c j cov meas charts mp emb sys
  let R := LinearMap.range (del ρ u.finite)
  have e : Rᗮ = d.space := by
    apply le_antisymm
    · intro f hf
      exact m.weak_classification c j cov meas charts mp emb sys d u.finite f
        (fun w => (R.mem_orthogonal' f).mp hf _ ⟨w,rfl⟩)
    · intro f hf
      refine (R.mem_orthogonal' f).mpr ?_
      rintro _ ⟨w,rfl⟩
      exact d.orthogonal _ u.hodge.orthogonal f hf w
  have eq : R.topologicalClosure = d.spaceᗮ := by
    rw [← e, Submodule.orthogonal_orthogonal_eq_closure]
  letI : FiniteDimensional ℂ d.space :=
    FiniteDimensional.of_finrank_pos (by rw [d.rank]; decide)
  refine ⟨u,e,eq,?_,?_⟩
  · rw [eq]
    exact Submodule.isCompl_orthogonal_of_completeSpace
  intro f
  change ∃! y : d.space, f - y.val ∈ R.topologicalClosure
  simp only [eq]
  refine ⟨d.space.orthogonalProjection f,Submodule.sub_orthogonalProjection_mem_orthogonal _,?_⟩
  intro y hy
  exact Subtype.ext (Submodule.eq_orthogonalProjection_of_mem_orthogonal y.property hy).symm

#print axioms splits_of_disks
end HyperbolicData
open private Bolza.Geo.metric_exists Bolza.Geo.labels from MExact

theorem marked_splitting {B : Uniformized Quintic.base.moduli} (e : B.Y = Quintic.base)
    (mark : B.Y.Curve) (sides : Mirrors.Oct.Presentation (B.cover mark))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => B.cover x z)
    (o : OrdinaryProjection B.Y B.cover) :
    ∃ (ρ : Point → ℝ) (d : HyperbolicData ρ) (u : Energy d.density),
      MeasurePreserving (fun x => Quintic.basePoint (chosenIdentification e x))
        (area B.ν) (SheetArea.measure ρ) ∧ Splits d.density u := by
  obtain ⟨ρ,m,m_eq⟩ := Bolza.Geo.metric_exists (B:=B) e o
  have h := (Mirrors.Oct.presentation_iff.mp sides).lengths B.centered
  let d := m.ofLengths h
  let j := chosenIdentification e
  have cover : ∀ x z, z ∈ ball (0:ℂ) diskRadius →
      Quintic.basePoint (j (B.cover x z)) = d.disks.cover (Quintic.basePoint (j x)) z := by
    intro x z hz
    have u : z ∈ ball (0:ℂ) 1 := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
    change _ = d.extend _ _
    rw [d.interior _ u]
    change Quintic.basePoint (chosenIdentification e _) =
      OctagonCentral.pulled B m.e (Quintic.basePoint (chosenIdentification e x)) z
    rw [Bolza.Geo.labels,Bolza.Geo.labels,m_eq]
    exact congrFun (SharedDisk.origin (B:=B) e x).symm z
  let f := j.toMeasurableEquiv.trans SheetArea.borelEquiv
  have mp := monic_measure j B.centered B.charts d.disks cover
  obtain ⟨u,hS⟩ := d.splits_of_disks B.centered f.toEquiv cover meas B.charts mp
    f.measurableEmbedding h
  exact ⟨ρ,d,u,mp,hS⟩

/-- The one-form splitting on one marked curve. The density is paired
with the actual probability area after the factor 4π is restored. -/
theorem splitting_gauge (d : UniformDisk Quintic.base) (mark : Quintic.base.Curve)
    (sides : Mirrors.Oct.Presentation (d.cover mark))
    (o : OrdinaryProjection Quintic.base d.cover) :
    ∃ (a : Quintic.base.Curve → ℂ) (ha : ∀ x, ‖a x‖ = 1),
      turnCharts d.cover a mark = d.cover mark ∧
      (∀ z ∈ Tube.unitDisk, Measurable fun x => turnCharts d.cover a x z) ∧
      ∃ (ρ : Point → ℝ) (m : HyperbolicData ρ) (u : Energy m.density),
        MeasurePreserving Quintic.basePoint (area (d.orientedBase ha).ν) (SheetArea.measure ρ) ∧
        Splits m.density u := by
  obtain ⟨a,ha,fix,meas⟩ := orient_at d.centered d.charts mark
  refine ⟨a,ha,fix,meas,?_⟩
  apply marked_splitting (B:=d.orientedBase ha) rfl mark
  · change Mirrors.Oct.Presentation (turnCharts d.cover a mark)
    rwa [fix]
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact meas z hz
  · intro x hx hn
    let r : ℂ → ℂ := fun z => a x * z
    have hr : DifferentiableAt ℂ r 0 := (differentiableAt_const _).mul differentiableAt_id
    have t : DifferentiableAt ℂ
        (fun z => Quintic.base.xCoord (d.cover x z)) (r 0) := by
      rw [show r 0 = 0 from mul_zero _]
      exact o x hx hn
    exact t.comp (0:ℂ) hr

#print axioms marked_splitting
#print axioms splitting_gauge
end
end Bolza.Geo
