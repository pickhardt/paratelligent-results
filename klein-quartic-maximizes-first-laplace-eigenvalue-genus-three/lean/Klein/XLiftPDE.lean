import XLiftField

/-! # The differential equation at chamber points

Applying the linear continuous representative to the operator equation
recovers an identity on the closed sectors. This step gives the
equation on the mirrors and at their endpoints as well. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open scoped Topology RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
attribute [local instance] faces_full
variable {u : UpperUniformization} {g : ℝ}

private theorem scalar_equation {Q : RealField} (h : ∀ i, ContDiff ℝ 2 (Q i))
    {w : Raw} (j : HasJet Q w) (m : delta w = g • valL w)
    (x : Faces) : lapAt (Q x.1) x.2.val = g * Q x.1 x.2.val := by
  have e := congrArg continuousRep m
  change continuousRep (-hes false false w - hes true true w) = _ at e
  have a (i : Bool) := continuousRep_eq (hes i i w) (second_cont Q h i i) (j.second i i)
  rw [map_sub,map_neg,map_smul,a false,a true,continuousRep_eq (valL w) (field_cont Q h) j.value] at e
  rw [← lapAt_trace]
  exact congrFun e x

def ChartEquation (g : ℝ) (P : Field) : Prop :=
  ∀ (j : Fin 16) (i : Atlas.Face) (z : ℂ), z ∈ Hurwitz.sector →
    lapAt (takeCoord j ∘ P i) z = g * takeCoord j (P i z)

theorem SmoothChart.equation {s : ScalarInputs u g} {w : ColumnSpace Bulk} {P : Field}
    (a : SmoothChart s.coding w P)
    (m : s.analysis.tiling.domain.calculus.lap w = g • s.analysis.tiling.domain.calculus.u w) :
    ChartEquation g P := by
  intro j i z hz
  obtain ⟨Q,h,t,e⟩ := a j
  have r := (sector_radius hz).trans_lt (by norm_num : (0.301:ℝ) < 0.4)
  have m' : delta (s.coding.graph.jet (w j)) = g • valL (s.coding.graph.jet (w j)) :=
    congrArg (fun y : ColumnSpace Bulk => y j) m
  rw [← lapAt_loc (g := takeCoord j ∘ P i) (e i) z r,← e i z r]
  exact scalar_equation h t m' (i,⟨z,hz⟩)

theorem SmoothChart.value {c : Coding} {w : ColumnSpace Bulk} {P : Field}
    (a : SmoothChart c w P) (x : Faces) :
    joinFields (c.view valL) w x = P x.1 x.2.val := by
  apply assemble_ext
  intro j
  obtain ⟨Q,h,t,e⟩ := a j
  have r := (sector_radius x.2.property).trans_lt (by norm_num : (0.301:ℝ) < 0.4)
  rw [take_join,← e _ _ r]
  exact congrFun (continuousRep_eq _ (field_cont Q h) t.value) x

theorem projected_lift (s : ScalarInputs u g) :
    ∃ v : ℂ → Vec, ContDiffOn ℝ 2 v (ball (0:ℂ) 1) ∧ Periodic v ∧
      SmoothChart s.coding s.analysis.tiling.projected (fun i => v ∘ place i) ∧
      ChartEquation g (fun i => v ∘ place i) := by
  let a := s.analysis.tiling
  have h := a.spectrum.operators.first (a.domain.u a.f)
  obtain ⟨v,d,k,r⟩ := eigen_chart s a.projected h.1 h.2
  exact ⟨v,d,k,r,r.equation (s := s) h.2⟩

#print axioms SmoothChart.equation
#print axioms SmoothChart.value
#print axioms projected_lift
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
