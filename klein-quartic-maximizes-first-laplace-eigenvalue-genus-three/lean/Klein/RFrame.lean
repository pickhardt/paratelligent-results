import RLayout

/-! A chart at an arbitrary chamber is the transport of the corresponding
base chart. The inverse needed to recover base points is another label
action, so continuity requires no assumption on the cut coordinates. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

open MeasureTheory Filter ComplexColumn Symmetry.Projective

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

def turned (u : Motion) (e : Bool) : Motion where
  origin := direct e u.origin
  phase := direct e u.phase
  inside := by cases e <;> simp [direct_value,u.inside]
  unit := by cases e <;> simp [direct_value,u.unit]

theorem turned_apply (u : Motion) (e : Bool) (z : ℂ) :
    (turned u e).atZ (direct e z) = direct e (u.atZ z) := by
  cases e <;> simp [Motion.atZ,turned,direct_value,map_div₀]

def frame (x : S) : Motion :=
  (r.cover.lift (a.label x)).comp (turned (r.base (a.basePoint x)) (a.light x))

theorem frame_site (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    (r.frame x).atZ (direct (a.light x) z) = r.site x z := by
  have h : ‖direct (a.light x) z‖ < 1 := by
    cases a.light x <;> simp [direct_value,hz]
  rw [frame, Motion.comp_apply _ _ h, turned_apply]
  rfl

theorem frame_origin (x : S) : (r.frame x).origin = r.center x := by
  simpa [center,Motion.zero] using r.frame_site x (z:=0) (by simp)

include r in
private theorem selected {X : Type} [TopologicalSpace X] (v : Symmetry.G → S → X)
    (c : ∀ k, Continuous (v k)) : Continuous (fun x => v (a.label x) x) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (c (a.label x)).continuousAt.congr_of_eventuallyEq ?_
  have h : ∀ᶠ y in 𝓝 x, a.label y = a.label x :=
    r.label.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({a.label x} : Set Symmetry.G)).mem_nhds (Set.mem_singleton _))
  filter_upwards [h] with y e
  rw [e]

include r in
theorem base_continuous : Continuous a.basePoint := by
  have e : a.basePoint = fun x => a.move slides (relative (a.label x) 0) x := by
    funext x
    apply (a.move slides (a.label x)).injective
    rw [a.rebuild,←a.move_times _ _ _ (times_relative (a.label x) 0),a.move_one]
  rw [e]
  exact r.selected (fun k => a.move slides (relative k 0)) (fun _ => r.motion _)

include r in
theorem light_continuous : Continuous a.light :=
  r.selected (fun k _ => (item k).sign) (fun _ => continuous_const)

omit [MeasurableSpace S] in
private theorem den_continuous (f : Motion) {u : S → ℂ} (c : Continuous u) :
    Continuous (fun x => f.den (u x)) :=
  continuous_const.add (continuous_const.mul (continuous_const.mul c))

theorem origin_continuous : Continuous (fun x => (r.frame x).origin) := by
  apply r.selected (fun k x => ((r.cover.lift k).comp
    (turned (r.base (a.basePoint x)) (item k).sign)).origin)
  intro k
  let u := fun x => turned (r.base (a.basePoint x)) (item k).sign
  have co : Continuous (fun x => (u x).origin) :=
    (direct (item k).sign).toContinuousLinearEquiv.continuous.comp
      (r.origin.comp r.base_continuous)
  let f := r.cover.lift k
  change Continuous (fun x => (f.origin + f.phase*(u x).origin)/f.den (u x).origin)
  exact (continuous_const.add (continuous_const.mul co)).div (den_continuous f co)
    (fun x => f.den_ne (u x).inside)

theorem phase_continuous : Continuous (fun x => (r.frame x).phase) := by
  apply r.selected (fun k x => ((r.cover.lift k).comp
    (turned (r.base (a.basePoint x)) (item k).sign)).phase)
  intro k
  let u := fun x => turned (r.base (a.basePoint x)) (item k).sign
  have co : Continuous (fun x => (u x).origin) :=
    (direct (item k).sign).toContinuousLinearEquiv.continuous.comp
      (r.origin.comp r.base_continuous)
  have cp : Continuous (fun x => (u x).phase) :=
    (direct (item k).sign).toContinuousLinearEquiv.continuous.comp
      (r.phase.comp r.base_continuous)
  let f := r.cover.lift k
  have dc := den_continuous f co
  change Continuous (fun x => f.turn (u x).origin * (u x).phase)
  exact ((continuous_const.mul (Complex.continuous_conj.comp dc)).div dc
    (fun x => f.den_ne (u x).inside)).mul cp

#print axioms frame_site
#print axioms origin_continuous
#print axioms phase_continuous

end Layout
end
end Klein.Stability.Tiles.Triangulation
