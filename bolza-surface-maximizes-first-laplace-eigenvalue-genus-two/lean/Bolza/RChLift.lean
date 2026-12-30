import RChart
import IChartCoordinates
import IChartChange
import LTestPatch

/-! # Analytic lifts to the marked disk

Each germ lifts analytically to the disk centered at its value. Moving
the center in the fixed disk then gives a lift to that same disk for
all germs, including those based at branch points and infinity.
-/
namespace Bolza.Geo.UniformDisk
open Quintic PeriodSym.Curve GeoProducts Filter Topology Metric DiskLift
open Crossing Tube
open private Bolza.Poincare.Center.Probe.inverse_shift from LTestPatch
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000

variable (b : UniformDisk Quintic.base)
  (o : Crossing.OrdinaryProjection Quintic.base b.cover) (x : Quintic.base.Curve)

theorem onto_disk (y : Quintic.base.Curve) :
    ∃ z ∈ ball (0:ℂ) 1, b.cover x z = y := by
  obtain ⟨c,onto⟩ := b.centered.onto
  obtain ⟨t,ht,e⟩ := onto x
  obtain ⟨r,hr,h⟩ := b.centered.move c t ht
  obtain ⟨w,hw,k⟩ := onto y
  rw [e] at h
  exact ⟨_,shift_ball ht hr hw,(h w hw).trans k⟩

include o

theorem germ_at_center (a : CurveGerm) :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z a.t ∧ Z a.t = 0 ∧
      ∀ᶠ z in 𝓝 a.t, b.cover (basePoint.symm (a.point a.t)) (Z z) = basePoint.symm (a.point z) := by
  let p := b.cover
  let j := basePoint
  let c : Centered p := b.centered
  let x := j.symm (a.point a.t)
  let T : ℂ → ℂ := fun z => a.t + z
  have t : T 0 = a.t := add_zero _
  have tA : AnalyticAt ℂ T 0 := analyticAt_const.add analyticAt_id
  have h : ∀ᶠ z in 𝓝 (0:ℂ), (a.y (T z))^2 = DiskLift.equation a.reciprocal (a.x (T z)) := by
    simp only [DiskLift.equation,ite_apply]
    exact tA.continuousAt.eventually (by rw [t]; exact a.equation)
  have w : Written (j ∘ p x) :=
    of_charts (SharedDisk.charts rfl b.centered (o.forward b.centered) x 0 (mem_ball_self one_pos))
  have mid : Coordinates a.reciprocal ((j ∘ p x) 0) (a.x (T 0),a.y (T 0)) := by
    rw [Function.comp_apply,c.center,show j x = a.point a.t from j.apply_symm_apply _,t]
    have e := a.equation.self_of_nhds
    unfold CurveGerm.point
    cases i : a.reciprocal
    · rw [i] at e
      exact basePoint_finite _ e
    · rw [i] at e
      exact basePoint_infinite _ e
  obtain ⟨A,b,r,K⟩ := w.in_patch mid
  obtain ⟨E,o,d⟩ := c.op x
  have I : Set.InjOn (p x) E.source := d ▸ E.injOn
  have Q : ∀ᶠ z in 𝓝 (0:ℂ), (A z).2^2 = DiskLift.equation a.reciprocal (A z).1 :=
    K.mono fun _ k => (DiskLift.value k).1
  have R : ∀ᶠ z in 𝓝 (0:ℂ), p x z = (j.symm ∘ read a.reciprocal) ((A z).1,(A z).2) := by
    filter_upwards [K] with z hz
    have f := congrArg j.symm (DiskLift.value hz).2
    rw [Function.comp_apply,Equiv.symm_apply_apply] at f
    exact f
  have hU : AnalyticAt ℂ (a.x ∘ T) 0 :=
    (show AnalyticAt ℂ a.x (T 0) by rw [t]; exact a.analytic_x).comp tA
  have hV : AnalyticAt ℂ (a.y ∘ T) 0 :=
    (show AnalyticAt ℂ a.y (T 0) by rw [t]; exact a.analytic_y).comp tA
  obtain ⟨Z,f,i,k⟩ := Parameter.change
    (P := DiskLift.equation a.reciprocal) (L := j.symm ∘ read a.reciprocal)
    (u := fun z => (A z).1) (v := fun z => (A z).2)
    (U := a.x ∘ T) (V := a.y ∘ T)
    (E.open_source.mem_nhds o) I (analyticAt_fst.comp b) (analyticAt_snd.comp b) Q R
    (DiskLift.analytic a.reciprocal _) (simple a.reciprocal _) hU hV h
    (congrArg Prod.fst r.symm) (congrArg Prod.snd r.symm)
  let S : ℂ → ℂ := fun z => z - a.t
  have sn : S a.t = 0 := sub_self _
  have sa : AnalyticAt ℂ S a.t := analyticAt_id.sub analyticAt_const
  refine ⟨Z ∘ S,(show AnalyticAt ℂ Z (S a.t) by rwa [sn]).comp sa,
    by rw [Function.comp_apply,sn,i],?_⟩
  have lim : Tendsto S (𝓝 a.t) (𝓝 0) := by simpa only [sn] using sa.continuousAt.tendsto
  filter_upwards [lim.eventually k] with z hz
  change p x (Z (S z)) = j.symm (a.point z)
  change p x (Z (S z)) = j.symm (a.point (T (S z))) at hz
  rwa [show T (S z) = z by dsimp only [S,T]; abel] at hz

theorem germ_lift (a : CurveGerm) :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z a.t ∧ Z a.t ∈ ball (0:ℂ) 1 ∧
      ∀ᶠ z in 𝓝 a.t, basePoint (b.cover x (Z z)) = a.point z := by
  obtain ⟨t,ht,eq⟩ := b.onto_disk x (basePoint.symm (a.point a.t))
  obtain ⟨r,hr,h⟩ := b.centered.move x t ht
  rw [eq] at h
  obtain ⟨g,hg,g0,inv⟩ := Bolza.Poincare.Center.Probe.inverse_shift ht hr
  obtain ⟨Z,hZ,Z0,k⟩ := b.germ_at_center o a
  have an : AnalyticAt ℂ (g ∘ Z) a.t :=
    (show AnalyticAt ℂ g (Z a.t) by rwa [Z0]).comp hZ
  have e : (g ∘ Z) a.t = t := by rw [Function.comp_apply,Z0,g0]
  have lim : Tendsto Z (𝓝 a.t) (𝓝 0) := by simpa only [Z0] using hZ.continuousAt.tendsto
  refine ⟨_,an,e.symm ▸ ht,?_⟩
  have near : ∀ᶠ z in 𝓝 a.t, (g ∘ Z) z ∈ ball (0:ℂ) 1 :=
    an.continuousAt.eventually (isOpen_ball.mem_nhds (by rwa [e]))
  filter_upwards [near,lim.eventually inv,k] with z hz ez kz
  unfold Tube.shift at ez
  rw [← h _ hz,Function.comp_apply,ez,kz,Equiv.apply_symm_apply]

#print axioms onto_disk
#print axioms germ_at_center
#print axioms germ_lift
end
end Bolza.Geo.UniformDisk
