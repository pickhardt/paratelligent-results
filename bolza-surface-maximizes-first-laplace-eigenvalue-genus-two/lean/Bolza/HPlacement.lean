import HSum
import TwentyTrials
import WCutoffGeometry

/-! The scalar and quadratic partitions have the same cutoffs. One
scalar row determines their two jets. We retain the two functions
themselves, which are needed by the quadratic gluing argument. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag

theorem placement (a : q.MirrorIdentities) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∃ s : Pieces .T,
      ∀ᶠ w in 𝓝 (0:ℂ), let x := p (q.grid.chart k z) w
        q.term (split k).1 x = 1 ∧ q.term (leftSlot k) x = dilate s.A w ∧
        q.term (rightSlot k) x = dilate s.B w := by
  filter_upwards [full_triangle,q.clean k,a.t 0 k] with z hz c h
  let b := (split k).1
  let l := leftSlot k
  let r := rightSlot k
  obtain ⟨Z,⟨D⟩,pr⟩ := q.principal k hz
  have sideH := h hz c Z ⟨D⟩ (pr.mono (fun _ g => g.1))
  obtain ⟨el,ol,U,A,ul,hl⟩ := q.fit transition_diff c (sideH l (Or.inl rfl))
  obtain ⟨er,orr,V,B,vr,hr⟩ := q.fit transition_diff c (sideH r (Or.inr rfl))
  let L : Lens.Local := ⟨primary k z,primary_bound k hz,ol,orr,axesT 0 b,el,er⟩
  obtain ⟨sm,j⟩ := D.raw (axesT 0 b) .T
  obtain ⟨u,ha,va,ga,ra⟩ := ul.jets sm
  obtain ⟨v,hb,vb,gb,rb⟩ := vr.jets sm
  refine ⟨⟨L,_,U,V,A,B,sm,u,v,ha,hb,⟨?_,j,va,vb,ga,gb,ra,rb⟩⟩,?_⟩
  · exact congrArg ((axesT 0 b).raw .T) D.center
  filter_upwards [Weight.twice pr,Weight.twice hl,Weight.twice hr] with w hp al ar
  simp only [Tube.scaled,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at hp al ar
  exact ⟨hp.2,al.1,ar.1⟩

end
end Bolza.Quasi.Surface.Layout
