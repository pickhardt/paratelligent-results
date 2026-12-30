import ProjFrameChoice
import TwentyFields

/-! # Choosing a measurable frame without changing the marked disk

The heat trace is invariant under an arbitrary choice of tangent
angles. Rotation permutes the lifts at each point and preserves their
hyperbolic radii. We may therefore use a measurable choice of angles
while retaining the mark, the spectral resolution and the heat trace.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Filter Topology Metric Thermal Thermal.Geom
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : X → ℂ → X}

theorem rotate_trace {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1)
    {l : ℕ → ℝ} (h : DiskTrace ν p l) : DiskTrace ν (turnCharts p a) l := by
  obtain ⟨K,hi,hs,hp⟩ := h
  refine ⟨K,hi,hs,?_⟩
  intro x
  let A := rotateTangent (a x) (ha x)
  let e : {z : ℂ // z ∈ U ∧ z ≠ 0 ∧ turnCharts p a x z = x} ≃
      {z : ℂ // z ∈ U ∧ z ≠ 0 ∧ p x z = x} :=
    Equiv.subtypeEquiv A.toEquiv (by
      intro z
      change (z ∈ U ∧ z ≠ 0 ∧ p x (A z) = x) ↔ (A z ∈ U ∧ A z ≠ 0 ∧ p x (A z) = x)
      have ne : A z ≠ 0 ↔ z ≠ 0 := by rw [← map_zero A,A.injective.ne_iff,map_zero]
      rw [U,mem_ball,mem_ball,dist_zero_right,dist_zero_right,A.norm_map,ne])
  have he := e.hasSum_iff.mpr (hp x)
  have n (z) : ‖(e z).val‖ = ‖z.val‖ := A.norm_map z.val
  simpa only [Function.comp_def,d,n] using he

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X]
    [IsProbabilityMeasure ν] {centered : Tube.Centered p}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Layout ν p centered charts)

theorem measurable_layout (trace : DiskTrace ν p q.res.lam) :
    ∃ (b : X → ℂ) (c : Tube.Centered (turnCharts p b))
      (d : ∀ x, Disk.Chart ν (turnCharts p b x)) (s : Layout ν (turnCharts p b) c d),
      (∀ x, ‖b x‖ = 1) ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => turnCharts p b x z) ∧
      s.center = q.center ∧ turnCharts p b s.center = p q.center ∧
      s.res.lam = q.res.lam ∧ Tube.firstGap ν (turnCharts p b) = Tube.firstGap ν p ∧
      Tube.systole (turnCharts p b) = Tube.systole p ∧
      DiskTrace ν (turnCharts p b) s.res.lam := by
  obtain ⟨b,hb,refdisk,m,c,d,gap,sys,_,r,_,lam,_⟩ :=
    q.res.preserve_at centered charts q.center
  have mark : Mirrors.Mark (turnCharts p b q.center) := refdisk.symm ▸ q.mark
  have lengths : PeriodDisk.BolzaSystole (turnCharts p b) := by
    rw [PeriodDisk.BolzaSystole,turn_displacements hb]
    exact q.lengths
  let s : Layout ν (turnCharts p b) c d := ⟨lengths,r,q.center,mark⟩
  refine ⟨b,c,d,s,hb,m,rfl,refdisk,lam,gap,sys,?_⟩
  change DiskTrace ν (turnCharts p b) r.lam
  rw [lam]
  exact rotate_trace hb trace

#print axioms rotate_trace
#print axioms measurable_layout
end
end Bolza.Quasi.Surface.Layout
