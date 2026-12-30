import VChart
import VUpperArea
import VQuotient
import VPrincipal

/-! # Classical input and consequences for the 336 chambers

The external input is a holomorphic immersion of the upper half-plane
into the plane quartic invariant under the indicated principal group,
with hyperbolic area in the usual upper half-plane normalization.
In particular this interface assumes no converse to invariance. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

open Hurwitz DeckFrame Standard

structure UpperUniformization where
  p : ℂ → KleinCurve
  regular : UpperImmersion p
  periods : ∀ m ∈ KSV.principalGroup, ∀ w : ℂ, 0 < w.im → p (realFrac m w) = p w
  area : Measure KleinCurve
  local_area : UpperLocalArea p area
  mass : area.real Set.univ = 8 * Real.pi

namespace UpperUniformization
variable (u : UpperUniformization)

theorem invariant : u.regular.pull.Invariant := by
  intro q n z hz
  have m : realMatrix q.principal ∈ KSV.principalGroup := by
    rw [KSV.same]
    exact (KSV.exact_level _).mpr ⟨q,n,rfl⟩
  change u.p (upperPoint (q.principal.act z)) = u.p (upperPoint z)
  rw [upper_act q n hz]
  exact u.periods _ m _ (upper_pos hz)

def data : DiskData := ⟨u.regular.pull,u.invariant,u.area,u.mass,u.local_area.disk⟩

theorem exact_periods {w t : ℂ} (h : 0 < w.im) (k : 0 < t.im) :
    u.p w = u.p t ↔ ∃ m ∈ KSV.principalGroup, realFrac m w = t := by
  obtain ⟨z,hz,rfl⟩ := KSV.onto h
  obtain ⟨y,hy,rfl⟩ := KSV.onto k
  exact (u.data.exact_fibers hz hy).trans (KSV.orbit_iff hz hy)

theorem disk :
    ∃ H : Quotient orbits ≃ₜ KleinCurve, ∀ z : UnitDisk,
      H (Quotient.mk orbits z) = u.p (upperPoint z.val) :=
  u.data.quotient

def placeMap (p : Faces) := u.p (upperPoint (place p.1 p.2.val))

theorem glue :
    ∃ H : Quotient seams ≃ₜ KleinCurve, ∀ p : Faces,
      H (Quotient.mk seams p) = u.placeMap p :=
  u.data.cut_quotient

theorem measure : MeasurePreserving u.placeMap μ u.area := u.data.measure

theorem compact_image (E : Set Faces) (c : IsCompact E) :
    u.area (u.placeMap '' E) = μ E := u.data.compact_image E c

theorem differentials {f : Motion} (m : f ∈ gamma) {x : ℂ} (h : ‖x‖ < 1) :
    _root_.deriv f.atZ x • u.data.edge.disk.F (f.atZ x) = u.data.edge.disk.F x :=
  u.regular.pull.automorphic u.invariant m h

#print axioms data
#print axioms exact_periods
#print axioms disk
#print axioms glue
#print axioms measure
#print axioms compact_image
#print axioms differentials
end UpperUniformization
end
end Klein.Stability.Tiles.Triangulation
