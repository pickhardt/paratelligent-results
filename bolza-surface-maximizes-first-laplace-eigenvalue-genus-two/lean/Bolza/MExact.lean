import IGreenMetric
import IChartCriterion
import GMonicPhase
import GMonicArea
import MSelected

/-! # Dimension and regularity from central geometry

The monic products supply six independent real solutions. The opposite
inequality uses the marked octagon, so these products exhaust the weak
kernel. Their explicit representatives then give Weyl regularity.
Neither the Laplace eigenbasis nor the heat trace enters the argument.
-/
namespace Bolza.Geo
open Quasi Quasi.Surface Poincare.Center Filter Topology MeasureTheory
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 30500

open Crossing GeoProducts Metric DiskCharts

/-- Work on just the marked surface. No uniformization of the rest of
moduli space is required to identify this kernel. -/
private theorem metric_exists {B : Uniformized Quintic.base.moduli}
    (e : B.Y = Quintic.base) (o : OrdinaryProjection B.Y B.cover) :
    ∃ ρ : Point → ℝ, ∃ m : CommonMetric B ρ, m.e = (SharedDisk.pointEquiv e).symm := by
  let j := SharedDisk.pointEquiv e
  let p := SharedDisk.named B e
  let v := fun x => SharedDisk.speed (p x)
  let ρ := fun x => (2 / ‖v x 0‖)^2
  have a := o.forward B.centered
  have g : ∀ x z, z ∈ ball (0:ℂ) 1 → Front (p x) (v x) z ∨ Back (p x) (v x) z :=
    fun x z hz => SharedDisk.charts e B.centered a (j.symm x) z hz
  have iso : ∀ x z, z ∈ ball (0:ℂ) 1 →
      Real.sqrt (ρ (p x z)) * ‖v x z‖ = 2 / (1 - ‖z‖^2) := by
    intro x z hz
    let y := j.symm x
    change Real.sqrt ((2 / ‖SharedDisk.speed (j ∘ B.cover (j.symm (j (B.cover y z)))) 0‖)^2) *
      ‖SharedDisk.speed (j ∘ B.cover y) z‖ = 2 / (1 - ‖z‖^2)
    rw [Equiv.symm_apply_apply]
    exact SharedDisk.isometry e B.centered a y z hz
  have scale : ∀ x, Real.sqrt (ρ x) * ‖v x 0‖ = 2 := by
    intro x
    simpa [p,SharedDisk.center] using iso x 0 (mem_ball_self one_pos)
  have pos : ∀ x, 0 < ρ x := by
    intro x
    apply Real.sqrt_pos.mp
    by_contra! b
    nlinarith [scale x,mul_nonpos_of_nonpos_of_nonneg b (norm_nonneg (v x 0))]
  exact ⟨ρ, {
    positive := pos
    e := j.symm
    measure := SharedDisk.area (B:=B) e v (fun x => g x 0 (mem_ball_self one_pos)) scale
    velocity := v
    charts := g
    isometry := iso
    rotations := disk_rotations B.centered j.symm (velocity:=v) g
  }, rfl⟩

private theorem labels {Y : Quintic} (e : Y = Quintic.base) (x : Y.Curve) :
    Quintic.basePoint (chosenIdentification e x) = SharedDisk.pointEquiv e x := by
  subst Y
  rfl

theorem exact_and_regular {B : Uniformized Quintic.base.moduli} (e : B.Y = Quintic.base)
    (mark : B.Y.Curve) (sides : Mirrors.Oct.Presentation (B.cover mark))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => B.cover x z)
    (o : OrdinaryProjection B.Y B.cover) :
    let core := (canonical B.centered (area B.ν)).core (central_stokes B)
    Module.finrank ℝ core.diskTests.toLowering.harmonic = 6 ∧
      MonicFrames.analyticSpan B.centered (area B.ν) = core.diskTests.toLowering.harmonic ∧
      AnalyticModel.Weyl core := by
  obtain ⟨ρ,m,m_eq⟩ := metric_exists (B:=B) e o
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
    rw [labels,labels,m_eq]
    exact congrFun (SharedDisk.origin (B:=B) e x).symm z
  let k := d.monicFrames B.centered (fun x => Quintic.basePoint (j x))
    (monic_measure j B.centered B.charts d.disks cover) cover
  let w := d.density.product
  have up := marked_upper (B:=B) mark sides meas
  have eq := k.weak_rank w meas (central_stokes B) up
  have inc := MonicFrames.analytic_le (central_stokes B)
  have span := k.complete_range w meas inc eq
  exact ⟨eq,le_antisymm inc (span ▸ k.monic_le w meas),k.regular w meas (central_stokes B) eq⟩

/-- A uniformized model of the single quintic, after pointwise rotation. -/
def UniformDisk.orientedBase (d : UniformDisk Quintic.base) {a : Quintic.base.Curve → ℂ}
    (ha : ∀ x, ‖a x‖ = 1) : Uniformized Quintic.base.moduli :=
  ⟨Quintic.base,rfl,d.ν,d.prob,turnCharts d.cover a,
   center_turn ha d.centered,chart_turn ha d.charts⟩

/-- A measurable system of disks, with the marked disk fixed, in which
the full weak kernel is six-dimensional and has analytic representatives. -/
theorem regular_gauge (d : UniformDisk Quintic.base) (mark : Quintic.base.Curve)
    (sides : Mirrors.Oct.Presentation (d.cover mark))
    (o : OrdinaryProjection Quintic.base d.cover) :
    ∃ (a : Quintic.base.Curve → ℂ) (ha : ∀ x, ‖a x‖ = 1),
      turnCharts d.cover a mark = d.cover mark ∧
      (∀ z ∈ Tube.unitDisk, Measurable fun x => turnCharts d.cover a x z) ∧
      let B := d.orientedBase ha
      let core := (canonical B.centered (area B.ν)).core (central_stokes B)
      Module.finrank ℝ core.diskTests.toLowering.harmonic = 6 ∧
      MonicFrames.analyticSpan B.centered (area B.ν) = core.diskTests.toLowering.harmonic ∧
      AnalyticModel.Weyl core := by
  obtain ⟨a,ha,fix,meas⟩ := orient_at d.centered d.charts mark
  refine ⟨a,ha,fix,meas,?_⟩
  apply exact_and_regular (B:=d.orientedBase ha) rfl mark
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

#print axioms exact_and_regular
#print axioms regular_gauge
end
end Bolza.Geo
