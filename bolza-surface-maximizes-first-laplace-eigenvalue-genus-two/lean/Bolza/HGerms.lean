import HPlacement
import HNeighbors
import WBochnerBlend

/-! Construction of the centered polynomial germs from a disk column.
Only the statement about the values on the 96 triangles is needed
almost everywhere. Smoothness was obtained at every surface point. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)
open Mirrors.Flag

def centeredGerms (a : q.MirrorIdentities) (m : MirrorRows q.mirrors d.piece)
    {raw : Weight.L (area ν)}
    (v : ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      raw (q.grid.chart k z) = d.piece (split k).1 (primary k z))
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun y => q.blendChart d y z)) :
    CenteredGerms raw where
  chart := q.blendChart d
  measurable := meas
  localForm := by
    apply q.transfer
    intro k
    filter_upwards [full_triangle,q.placement a k,v k] with z hz s val
    obtain ⟨s,cut⟩ := s
    let y := q.grid.chart k z
    let i := (split k).1
    let u := primary k z
    have e : y = q.disk i u := q.grid_disk k hz
    have hu : ‖u‖^2 ≤ 0.23 := (primary_bound k hz).trans (by norm_num)
    have h : y ∈ q.disk i '' Window.innerDisk := ⟨u,Window.mem_inner.mpr hu,e.symm⟩
    have l := q.adjacent_piece d m i (leftSlot k) hu
    have r := q.adjacent_piece d m i (rightSlot k) hu
    rw [← e] at l r
    obtain ⟨U,u',au,lu⟩ := l
    obtain ⟨V,v',av,rv⟩ := r
    refine ⟨.T,s,q.component d y i,U,V,(q.active_piece d y i h).1,u',v',au,av,?_,
      q.reduce_chart d k hz s cut U V lu rv⟩
    rw [val,e,q.component_zero d i hu,star_star]
end
end Bolza.Quasi.Surface.Layout
