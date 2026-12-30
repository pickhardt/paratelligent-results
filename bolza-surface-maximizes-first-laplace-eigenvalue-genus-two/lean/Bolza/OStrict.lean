import OSplit
import OPointwise

/-! # Comparing an isolated pair of uniformizations

Construct the central trial space and the one-form decomposition on the
same marked disk. Only the competitor enters the crossing expansion.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Filter Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

open Crossing GeoProducts Metric Poincare.Center
open private Bolza.Geo.metric_exists Bolza.Geo.labels from MExact

private def single_trials {B : Uniformized Quintic.base.moduli}
    (s : CentralSpectral B) {ρ : Point → ℝ} (m : HyperbolicData ρ)
    (k : MonicFrames B.centered (area B.ν) m.disks) :
    CenterCharts B m.density.product.Q := by
  let q := s.inputs.octagon.layout
  let r := Crossing.TriangleCentral.program
  let w := m.density.product
  have rank := s.exact_rank k w
  let model := k.model w s.meas s.inputs.stokes rank
  have reg := k.regular w s.meas s.inputs.stokes rank
  let c := B.centered
  have analytic := (q.adjusted r q.identities s.trace).classical_estimates c
  exact ⟨q.adjusted r q.identities s.trace,q.mirrorGerm,
    q.patches_adjusted r q.identities s.trace s.meas,
    q.quadraticCharts r q.identities s.trace s.meas s.inputs.stokes model reg,
    q.sector_adjusted r q.identities s.trace,q.adjusted_sixDisks r q.identities s.trace,
    Classical.choice analytic.1,analytic.2⟩

private theorem relabel_base {Y Z : Quintic} (e : Y = Z) {p : Y.Curve → ℂ → Y.Curve}
    (a : Crossing.Forward Y p) :
    Crossing.Forward Z (transported (chosenIdentification e).symm p) := by
  subst Z
  exact a

theorem strict_pair {B : Crossing.Uniformized Quintic.base.moduli} {x : Moduli}
    (e : B.Y = Quintic.base) (s : CentralSpectral B)
    (ob : Crossing.OrdinaryProjection B.Y B.cover) (l : ClassicalPeriods)
    (T : Crossing.Uniformized x) (normal : T.Y.Normal)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun y => T.cover y z)
    (o : Crossing.AlgebraicDisks T) (v : DiskBasis (area T.ν) T.cover)
    (ne : x ≠ Quintic.base.moduli) (high : 3.838886 ≤ T.gap) :
    T.gap < B.gap := by
  obtain ⟨ρ,m,m_eq⟩ := Bolza.Geo.metric_exists (B:=B) e ob
  have h := (Mirrors.Oct.presentation_iff.mp s.sides).lengths B.centered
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
  let m := d
  let frames := m.monicFrames B.centered (fun x => Quintic.basePoint (j x)) mp cover
  have u := m.energy_of_disks B.centered f.toEquiv cover s.meas B.charts mp
    f.measurableEmbedding h
  have src := relabel_base e (ob.forward B.centered)
  let c := (o.charts meas).raw.normalized normal
  let four := Crossing.DiskOps.four (M:=T) v.spectralData c.meas c.forms c.isometric
  obtain ⟨f⟩ := (c.toCurveForms four.contractions.expansion).forms
  let k := l.k.bilinear l.a.pairing m.density
  have transport := transport_of_pairing l.a.basis.separate m k l.a.primitives l.eh l.a.basis.paired
  obtain ⟨h,size,cap,q,φ,real,same⟩ := UniformContours.from_uniformized
    l.a.basis.separate m k l.a.primitives l.ex u l.H l.eh transport f high
  have rep : Deformed m.density x ‖h‖ := ⟨h,rfl,by linarith only [size],q,φ,real,same⟩
  have pos : 0 < ‖h‖ := by
    apply lt_of_le_of_ne (norm_nonneg h)
    intro e
    exact ne (UniformContours.origin l.a.basis.separate m k l.a.primitives l.ex u l.H x (e.symm ▸ rep))
  have small (z : Point) : ‖m.density.product.quadratic.bel h z‖ < 1 := (cap z).trans (by norm_num)
  obtain ⟨g⟩ := MarkedDisk.identify (B:=B) (T:=T) j src
    φ o same m frames (fun _ => rfl) h small real
  let z := single_trials s m frames
  have loss : T.gap - B.gap ≤ -0.0648*‖h‖^2 :=
    z.a.monic_drop z.h z.sectors z.disks g.e T.centered T.charts
      (calculus_of_charts T.centered T.charts) g.curvature z.mean z.sob frames
      m.density.product φ g.D g.read h small real pos size.le
  linarith only [loss, sq_pos_of_pos pos]

#print axioms strict_pair
end
end Bolza.Geo
