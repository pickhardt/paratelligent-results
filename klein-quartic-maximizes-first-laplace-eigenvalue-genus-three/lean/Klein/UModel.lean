import UDomain
import RTiling

/-! The cut and the projective immersion determine the reference
chambers, their centers and a single template in the spectral disk. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz DeckFrame _root_.Metric
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Projection
variable (u : Projection) (c : Cut a sector)

omit [TopologicalSpace S] in
theorem trial_origin (a : Triangulation H μ ν g) (x : S) :
    (Hurwitz.centered (a.trial x)).origin = a.trial x := if_pos (a.trial_lt x)

variable [CompactSpace S]

def chambers : Chambers a where
  uniform := u.uniform
  base x := Hurwitz.shift.comp (Hurwitz.centered (a.trial x))
  origin := by
    simp only [Motion.comp,trial_origin]
    exact continuous_iff_continuousAt.mpr fun x =>
      (Hurwitz.shift.jac (a.trial_lt x)).continuousAt.comp c.trial_cont.continuousAt
  phase := by
    simp only [Motion.comp,trial_origin,centered_phase,mul_one,Motion.turn]
    have dc : Continuous (fun x => Hurwitz.shift.den (a.trial x)) :=
      continuous_const.add (continuous_const.mul (continuous_const.mul c.trial_cont))
    exact (continuous_const.mul (Complex.continuous_conj.comp dc)).div dc
      (fun x => Hurwitz.shift.den_ne (a.trial_lt x))
  label := c.label
  motion := c.move_cont

theorem site_eq (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    (u.chambers c).layout.site x z = place (a.label x) ((Hurwitz.centered (a.trial x)).atZ z) := by
  change diskAct lifts (a.label x)
    ((Hurwitz.shift.comp (Hurwitz.centered (a.trial (a.basePoint x)))).atZ z) = _
  rw [c.trial_base,Motion.comp_apply _ _ hz]
  rfl

theorem center_eq (x : S) : (u.chambers c).layout.center x = a.node x := by
  rw [Layout.center,u.site_eq c _ _ (by simp),Motion.zero,trial_origin,node]

theorem full : (u.chambers c).layout.Fundamental := by
  intro z hz
  obtain ⟨x,e⟩ := c.full hz
  refine ⟨x,?_⟩
  rw [u.center_eq c]
  exact e

def template : Template (u.chambers c).layout := by
  have has := c.exists_at 0 (z:=0) (by simp [sector])
  let o := has.choose
  have label : a.label o = 0 := has.choose_spec.1
  have zero : a.trial o = 0 := has.choose_spec.2
  refine ⟨o,label,a.trial,c.trial_cont.continuousOn,?_,?_,?_,c.mass⟩
  · intro x _
    rw [mem_closedBall,dist_zero_right]
    exact (a.trial_size x).trans (by norm_num)
  · intro x hx
    rw [u.center_eq c,node,hx,u.site_eq c o _ (a.trial_lt x),label,zero]
    simp [Motion.atZ,Hurwitz.centered]
  · intro x hx y hy e
    exact c.inject ((show a.label x = 0 from hx).trans (show a.label y = 0 from hy).symm) e

#print axioms chambers
#print axioms center_eq
#print axioms full
#print axioms template
end Projection
end
end Klein.Stability.Tiles.Triangulation

