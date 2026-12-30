import TwentyBlend
import TwentyInverse

/-! # The weighted field is twice continuously differentiable everywhere -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem germ (y : X) (j : Fin 6) : ∃ Z, q.Germ y j Z := by
  by_cases a : y ∈ q.disk j '' Window.innerDisk
  · obtain ⟨z,hz,rfl⟩ := a
    have b := Window.mem_inner.mp hz
    have d := Frame.local_word (f:=q.mirrors) q.lift centered (Flag.head j)
    obtain ⟨Z,⟨mapZ⟩,r⟩ := d.inverse_germ centered q.center z (by linarith only [b])
    refine ⟨Z,by rw [mapZ.center]; exact ⟨mapZ⟩,?_⟩
    filter_upwards [r] with w hw
    left
    have e : q.disk j (Z w) = Tube.scaled p (q.disk j z) w := hw.1
    rw [← e,point,Window.recover _ (q.disk_inj j) hw.2.le]
  · have c : ContinuousOn (q.disk j) (Metric.ball (0:ℂ) 1) :=
      (Frame.cont_word (f:=q.mirrors) q.lift centered charts (Flag.head j)).comp_continuousOn
        (charts q.center).cont
    refine ⟨fun _ => 1,dummy_map,?_⟩
    filter_upwards [Window.outside _ c centered charts a] with w hw
    exact Or.inr ⟨hw,cap_high (by norm_num)⟩

theorem boundary (t : Family) (e : Fin 6 → Axes) (y : X) :
    BoundarySum t (chart p (q.blend t e) y) :=
  q.boundary_of_germs t e y (q.germ y)

theorem smooth (t : Family) (e : Fin 6 → Axes) : C2 p (q.blend t e) :=
  fun y => (q.boundary t e y).smooth

#print axioms boundary
#print axioms smooth
end
end Bolza.Quasi.Surface.Layout
