import SeventeenPlane
import SeventeenEnergy

/-! # Building the signed cylinder from the universal plane

A choice of a real representative for each point of the axis is
used only at the center of a chart. No continuity is asserted for
this choice. The local inverses used in differentiation come from
the local homeomorphism, so they work across the seam. -/
namespace Bolza.Tube.Plane
open Set Filter Topology Metric MeasureTheory Real
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {ℓ : ℝ} (a : Plane p ℓ)

theorem coordinates (f : Cyl → X) (hf : IsLocalHomeomorph f)
    (eq : ∀ z, f (cylinderMap axis z) = a.q z)
    (center : ∀ x, p x 0 = x) (ct : ∀ x, ContinuousAt (p x) 0) :
    Nonempty (Parametrization f (scaled p)) := by
  choose r hr using axis_onto
  let base : Cyl → ℂ := fun y => ⟨r y.1,y.2⟩
  have hb (y : Cyl) : a.q (base y) = f y := by
    rw [← eq]
    simp [cylinderMap,base,hr]
  choose g z smooth metric rep using a.transition
  refine ⟨⟨hf, ?_, ?_, axis, axis_local, r, hr, fun y => g (base y),
    fun y => z _, fun y => smooth _, fun y => metric _, ?_⟩⟩
  · intro x
    simp [scaled,center]
  · intro x
    have h : ContinuousAt (p x) ((0:ℂ) / 2) := by simpa using ct x
    exact h.comp (f := fun z : ℂ => z/2) (x := 0) (continuousAt_id.div_const (2:ℂ))
  · intro y
    filter_upwards [rep (base y)] with v hv
    rw [hb, ← eq] at hv
    exact hv

variable [MeasurableSpace X] [T2Space X] [BorelSpace X] {ν : Measure X}
include a

theorem immersion (chart : ∀ x, Bolza.Disk.Chart ν (p x))
    (op : OpenDisks p) (center : ∀ x, p x 0 = x) :
    Nonempty (Immersion ν ℓ (scaled p)) := by
  have hq := a.projection op
  obtain ⟨f,hf,eq⟩ := quotient_factor axis_local axis_onto axis_period hq a.periodic
  have h (x : X) : ContinuousAt (p x) 0 :=
    (chart x).cont.continuousAt (ball_mem_nhds _ zero_lt_one)
  obtain ⟨c⟩ := a.coordinates f hf eq center h
  exact ⟨⟨a.pos,f,c,quotient_area axis_local.continuous axis_bij hq.continuous eq
    (a.area_law chart)⟩⟩

theorem comparison {d : ℝ} (chart : ∀ x, Bolza.Disk.Chart ν (p x))
    (op : OpenDisks p) (center : ∀ x, p x 0 = x)
    (gap : Poincare ν d (scaled p)) (high : 3.838878 ≤ d) :
    2 * π ≤ ℓ * sinh R ∧ 2.745426 < ℓ := by
  obtain ⟨c⟩ := a.immersion chart op center
  obtain ⟨_,⟨m⟩⟩ := mode_exists
  exact ⟨c.volume m gap (m.bound.le.trans high),c.length gap high⟩

#print axioms coordinates
#print axioms immersion
#print axioms comparison
end
end Bolza.Tube.Plane
