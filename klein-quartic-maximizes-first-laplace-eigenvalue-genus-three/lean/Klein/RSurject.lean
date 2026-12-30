import RDeck
import RFrame
import RQuotCone

/-! The deck translates cover the disk. The compact union of tile
centers therefore maps onto an open and closed part of the projective
quartic. Connectedness forces surjectivity. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}
open _root_.Metric Filter Topology

namespace Layout
variable (r : Layout a)

def Fundamental := ∀ z : ℂ, ‖z‖ < 1 → ∃ x : S, Related r.cover.deck (r.center x) z

theorem center_cont : Continuous r.center := by
  simpa only [r.frame_origin] using r.origin_continuous

theorem proj_cont : Continuous r.proj :=
  continuous_ofCone (f:=r.point) (fun i =>
    (r.cover.disk.hol i).continuousOn.comp_continuous r.center_cont
      (fun x => by simpa [mem_ball] using r.center_in x)) r.point_valid

theorem proj_open (h : r.Fundamental) : IsOpen (Set.range r.proj) := by
  apply chart_open
  rintro _ ⟨x,rfl⟩
  let u := r.cover.disk
  let f := r.frame x
  have hz : ‖(0:ℂ)‖ < 1 := by simp
  have o : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  refine ⟨u.chart f true,fun i =>
    (u.chart_hol f true i).analyticAt (isOpen_ball.mem_nhds o),
    u.chart_regular f true hz,⟨u.chart_valid f true hz,?_⟩,?_⟩
  · apply Subtype.ext
    change projector (u.chart f true 0) = projector (r.point x)
    rw [u.chart_zero,direct_triple]
    exact congrArg (fun z => projector (u.F z)) (r.frame_origin x)
  · filter_upwards [isOpen_ball.mem_nhds o] with z hz'
    have n : ‖z‖ < 1 := by simpa [mem_ball] using hz'
    obtain ⟨y,hy⟩ := h _ (f.maps n)
    refine ⟨u.chart_valid f true n,y,(ofCone_eq _ _).mpr ?_⟩
    rw [Uniformizer.chart,direct_triple,show direct true z = z by rfl]
    exact (r.cover.fibers _ _ (r.center_in y) (f.maps n)).mpr hy

variable [CompactSpace S] (h : r.Fundamental)
include h in
theorem onto : Function.Surjective r.proj := by
  have hc : IsClopen (Set.range r.proj) :=
    ⟨(isCompact_range r.proj_cont).isClosed,r.proj_open h⟩
  obtain ⟨x⟩ := has_point a
  exact Set.range_eq_univ.mp (Components.whole hc ⟨_,x,rfl⟩)

include h in
theorem quotient : IsQuotientMap r.proj :=
  r.proj_cont.isClosedMap.isQuotientMap r.proj_cont (r.onto h)

def glued : Quotient (Setoid.ker r.proj) ≃ₜ KleinCurve :=
  IsQuotientMap.homeomorph (f:=⟨r.proj,r.proj_cont⟩) (r.quotient h)

theorem identifies (x y : S) :
    r.glued h (Quotient.mk _ x) = r.glued h (Quotient.mk _ y) ↔
      Related r.cover.deck (r.center x) (r.center y) := r.fiber x y

#print axioms onto
#print axioms glued
end Layout
end
end Klein.Stability.Tiles.Triangulation
