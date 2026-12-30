import XLiftScalar

/-! # The trial field and the first eigenspace in chamber coordinates

The coordinate jets here come from the same scalar graph used in the
comparison. Their extensions are only prescribed on the smaller disk
containing every closed sector. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open scoped Topology RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
attribute [local instance] faces_full
variable {u : UpperUniformization} {g : ℝ}

def SmoothChart (c : Coding) (w : ColumnSpace Bulk) (P : Field) : Prop :=
  ∀ j : Fin 16, ∃ Q : RealField, (∀ i, ContDiff ℝ 2 (Q i)) ∧
    HasJet Q (c.graph.jet (w j)) ∧
    ∀ (i : Atlas.Face) (z : ℂ), ‖z‖ < 0.4 → Q i z = takeCoord j (P i z)

theorem eigen_chart (s : ScalarInputs u g) (w : ColumnSpace Bulk)
    (hw : s.analysis.tiling.domain.calculus.global w)
    (m : s.analysis.tiling.domain.calculus.lap w = g • s.analysis.tiling.domain.calculus.u w) :
    ∃ v : ℂ → Vec, ContDiffOn ℝ 2 v (ball (0:ℂ) 1) ∧ Periodic v ∧
      SmoothChart s.coding w (fun i => v ∘ place i) := by
  let d := s.coding.domain s.laws
  have k (i : Fin 16) := scalar_lift s (w i) ((global_iff d pole_measurable w).mp hw i)
    (show d.lap (w i) = g • d.u (w i) from congrArg (fun y : ColumnSpace Bulk => y i) m)
  unfold DiskValue at k
  choose f diff inv val using k
  let v : ℂ → Vec := fun t => assemble fun i => f i t
  have cv : ContDiffOn ℝ 2 (fun z j => f j z) (ball (0:ℂ) 1) := contDiffOn_pi.mpr diff
  refine ⟨v,assemble.contDiff.comp_contDiffOn cv,?_,?_⟩
  · intro y t hy ht h
    exact congrArg assemble (funext fun i => inv i y t hy ht h)
  · intro j
    obtain ⟨P,h,e⟩ := capped (diff j)
    refine ⟨P,h,scalar_jet s.coding (w j) P h ?_,?_⟩
    · intro x
      have r := (sector_radius x.2.property).trans_lt (by norm_num : (0.301:ℝ) < 0.4)
      exact (val j x).trans (e _ _ r).symm
    · intro i z hz
      exact (e _ _ hz).trans (take_assemble j (fun l => f l (place i z))).symm

theorem trial_chart (s : ScalarInputs u g) :
    SmoothChart s.coding s.analysis.tiling.f trialField := by
  intro j
  let P : RealField := fun i => takeCoord j ∘ trialField i
  have d (i : Atlas.Face) : ContDiff ℝ 2 (P i) := (takeCoord j).contDiff.comp (trialSmooth i)
  refine ⟨P,d,scalar_jet s.coding (s.analysis.tiling.f j) P d ?_,fun _ _ _ => rfl⟩
  intro x
  have t := s.analysis.smooth.rep.value x
  change joinFields (s.coding.view valL) s.analysis.tiling.f x = trialField x.1 x.2.val at t
  exact (take_join (s.coding.view valL) s.analysis.tiling.f x j).symm.trans (congrArg (takeCoord j) t)

#print axioms eigen_chart
#print axioms trial_chart
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
