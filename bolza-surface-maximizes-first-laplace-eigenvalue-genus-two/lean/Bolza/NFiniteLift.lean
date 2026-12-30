import NFinite
import IChartCoordinates

/-! # The scalar disk test space is the smooth algebraic test space

Lift any analytic curve germ into a disk around its central value. The
coordinate switch in the overlap and the choice of ordinate at a branch
point are provided by the same inverse chart construction used for the
automorphisms of the compact curve. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Filter Topology
open Crossing Crossing.DiskOps DiskLift
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5900000
set_option maxRecDepth 26000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
    (j : X ≃ Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)

include c cov in
theorem lift_germ (a : CurveGerm) :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z a.t ∧ Z a.t = 0 ∧
      ∀ᶠ z in 𝓝 a.t, p (j.symm (a.point a.t)) (Z z) = j.symm (a.point z) := by
  let x := j.symm (a.point a.t)
  let T : ℂ → ℂ := fun z => a.t + z
  have t : T 0 = a.t := add_zero _
  have tA : AnalyticAt ℂ T 0 := analyticAt_const.add analyticAt_id
  have h : ∀ᶠ z in 𝓝 (0:ℂ), (a.y (T z))^2 = DiskLift.equation a.reciprocal (a.x (T z)) := by
    simp only [DiskLift.equation,ite_apply]
    exact tA.continuousAt.eventually (by rw [t]; exact a.equation)
  have w : Written (j ∘ p x) := by
    obtain ⟨i,A,b,u⟩ := of_charts (m.charts (j x) 0 (mem_ball_self one_pos))
    refine ⟨i,A,b,?_⟩
    filter_upwards [m.at_origin j cov x,u] with z q hz
    rwa [q]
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

include cov in
theorem scalar_lift {g : X → ℂ} (h : Reg c ∞ 0 g) : ∃ w : functions, g = w ∘ j := by
  have s : (g ∘ j.symm) ∈ functions := by
    intro a
    obtain ⟨Z,aZ,zZ,e⟩ := m.lift_germ c j cov a
    have u := h (j.symm (a.point a.t))
    rw [zero,← zZ] at u
    have v : ContDiffAt ℝ ∞ Z a.t := aZ.contDiffAt.restrict_scalars ℝ
    apply (u.comp a.t v).congr_of_eventuallyEq
    filter_upwards [e] with z hz
    exact congrArg g hz.symm
  refine ⟨⟨_,s⟩,?_⟩
  funext x
  change g x = g (j.symm (j x))
  rw [Equiv.symm_apply_apply]

#print axioms lift_germ
#print axioms scalar_lift
end
end Bolza.Geo.HyperbolicData
