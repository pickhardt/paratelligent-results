import XLiftChart

/-! # Smooth chart changes on the whole disk

Periodicity of the disk lift gives descent before restricting to the
closed sectors. Hence differentiating through the reflection makes
sense even at a vertex. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open scoped Topology RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
attribute [local instance] faces_full
variable {u : UpperUniformization} {g : ℝ}

def ChartSmooth (P : Field) : Prop :=
  ∀ i, ContDiffOn ℝ 2 (P i) (ball (0:ℂ) 1)

def ChartDescent (P : Field) : Prop :=
  ∀ (i : Atlas.Face) (s : Wall) (z : ℂ), ‖z‖ < 1 →
    P (reflect false s i) z = P i (Glass.change s z)

theorem ChartDescent.forward {P : Field} (d : ChartDescent P) (i : Atlas.Face)
    (s : Wall) {z : ℂ} (h : ‖z‖ < 1) :
    P i z = P (reflect false s i) (Glass.change s z) := by
  have a := d (reflect false s i) s z h
  rw [reflect_twice] at a
  exact a

theorem ChartSmooth.at_point {P : Field} (d : ChartSmooth P) (i : Atlas.Face)
    {z : ℂ} (h : ‖z‖ < 1) : ContDiffAt ℝ 2 (P i) z :=
  (d i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h))

theorem eigen_field (s : ScalarInputs u g) (w : ColumnSpace Bulk)
    (hw : s.analysis.tiling.domain.calculus.global w)
    (m : s.analysis.tiling.domain.calculus.lap w = g • s.analysis.tiling.domain.calculus.u w) :
    ∃ P : Field, SmoothChart s.coding w P ∧ ChartSmooth P ∧ ChartDescent P := by
  obtain ⟨v,dv,inv,a⟩ := eigen_chart s w hw m
  refine ⟨fun i => v ∘ place i,a,?_,?_⟩
  · intro i z hz
    have h := mem_ball_zero_iff.mp hz
    have e := dv.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (place_in i h)))
    exact (e.comp z (place_smooth i h)).contDiffWithinAt
  · intro i b z h
    have t : ‖Glass.change b z‖ < 1 := by
      rw [← identify_mirror fixed_glass b h]
      exact mirror_in b h
    exact inv _ _ (place_in _ h) (place_in _ t) (adjacent i b h)

theorem trial_field (s : ScalarInputs u g) :
    SmoothChart s.coding s.analysis.tiling.f trialField ∧ ChartSmooth trialField :=
  ⟨trial_chart s,fun i => (trialSmooth i).contDiffOn⟩

#print axioms ChartDescent.forward
#print axioms ChartSmooth.at_point
#print axioms eigen_field
#print axioms trial_field
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
