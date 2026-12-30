import VForms
import VArea
import VDiskQuotient

/-! # The quartic presented by an invariant hyperbolic immersion

No fundamental-domain, seam or fiber assertion enters the data.
The disk and the disjoint union of closed sectors are fixed. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

open Hurwitz DeckFrame Standard

structure DiskData where
  disk : AffineMap
  invariant : disk.Invariant
  area : Measure KleinCurve
  mass : area.real Set.univ = 8 * Real.pi
  metric : LocalArea disk.point area

namespace DiskData
variable (s : DiskData)

instance finite : IsFiniteMeasure s.area where
  measure_univ_lt_top := by
    by_contra! h
    have e := top_unique h
    have p := s.mass
    rw [Measure.real,e,ENNReal.toReal_top] at p
    linarith [Real.pi_pos]

def edge : EdgeModel where
  disk := s.disk.uniformizer
  edges := s.disk.uniformizer.edges_of_periods (by
    intro x y hx hy e
    obtain ⟨f,hf,rfl⟩ := e
    rw [s.disk.reads _ hx,s.disk.reads _ hy,s.disk.period s.invariant hf _ hx])
  area := s.area
  mass := s.mass
  local_area := s.metric.charts _ s.disk.reads

theorem exact_fibers {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    s.disk.point x = s.disk.point y ↔ Related gamma x y := by
  rw [←s.disk.reads x hx,←s.disk.reads y hy]
  exact Standard.fibers s.edge hx hy

theorem quotient :
    ∃ H : Quotient orbits ≃ₜ KleinCurve, ∀ z : UnitDisk,
      H (Quotient.mk orbits z) = s.disk.point z.val := by
  obtain ⟨H,h⟩ := disk_quotient s.edge
  exact ⟨H,fun z => (h z).trans (s.disk.reads _ z.property)⟩

def placePoint (p : Faces) := s.disk.point (place p.1 p.2.val)

theorem placed : surfacePoint s.edge = s.placePoint :=
  funext fun p => s.disk.reads _ (place_in p.1 p.2.property.1)

theorem cut_quotient :
    ∃ H : Quotient seams ≃ₜ KleinCurve, ∀ p : Faces,
      H (Quotient.mk seams p) = s.placePoint p := by
  rw [←s.placed]
  exact identify s.edge

theorem measure : MeasurePreserving s.placePoint μ s.area := by
  rw [←s.placed]
  exact surface_preserving s.edge

theorem compact_image (E : Set Faces) (c : IsCompact E) :
    s.area (s.placePoint '' E) = μ E := by
  rw [←s.placed]
  exact image_area s.edge E c

#print axioms edge
#print axioms exact_fibers
#print axioms quotient
#print axioms cut_quotient
#print axioms measure
#print axioms compact_image
end DiskData
end
end Klein.Stability.Tiles.Triangulation
