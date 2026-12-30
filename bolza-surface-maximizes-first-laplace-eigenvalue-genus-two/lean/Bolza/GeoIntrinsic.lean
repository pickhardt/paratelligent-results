import GeoPullback

/-! Marked Hodge planes and unmarked points are independent of the
choice of a realization of a smooth complex structure. No regularity of
a selected family in the parameter is required. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X} (s : Smooth F.ref U A) (b : GeoProducts.Coeffs μ M)

/-- De Rham description of the holomorphic classes of a marked complex
structure on the underlying smooth surface. Only inclusion is required. -/
def Adapted (ν : T → ℂ) (D : Marked X) : Prop :=
  ∀ z ∈ (F.fiber D.point).hol, ∃ u : U × U,
    s.closed u ∧ s.periods u = Change.complexify D.change z ∧
    ∀ᵐ t ∂μ, OfType (ν t) (b.one u.1 t) (b.one u.2 t)

/-- Smooth integrability and the de Rham description, on all elliptic
members of the given family of harmonic Beltrami tensors. -/
def Integrates : Prop :=
  ∀ h, Elliptic (b.bel h) → ∃ D : Marked X, Adapted s b (b.bel h) D

variable {s b}

def Integrates.select (i : Integrates s b) : Structures F s b := by
  classical
  refine ⟨fun h => if e : Elliptic (b.bel h) then (i h e).choose else trivial F.base,?_⟩
  intro h e
  dsimp only
  rw [dif_pos e]
  exact (i h e).choose_spec

namespace Structures
variable (p : Structures F s b)

def replace (h : H) (D : Marked X) (a : Adapted s b (b.bel h) D) : Structures F s b := by
  classical
  refine ⟨fun k => if k = h then D else p.deform k,?_⟩
  intro k e
  dsimp only
  split
  · subst k; exact a
  · exact p.realize k e

variable [CompleteSpace U] (m : PeriodDisk.Model μ b.bel)
include m in
theorem inclusion (q : Structures F s b) {h : H} (hh : ‖h‖ ≤ 0.033) :
    F.atlas.periods (p.deform h) ≤ F.atlas.periods (q.deform h) := by
  intro c hc
  obtain ⟨u,hu,e⟩ := (p.pullback m).forms h hh c hc
  rw [← e]
  exact (q.pullback m).regular h hh u hu

include m in
theorem unique_plane (q : Structures F s b) {h : H} (hh : ‖h‖ ≤ 0.033) :
    F.atlas.periods (p.deform h) = F.atlas.periods (q.deform h) :=
  le_antisymm (p.inclusion m q hh) (q.inclusion m p hh)

include m in
theorem adapted_plane {h : H} (hh : ‖h‖ ≤ 0.033) {D : Marked X}
    (a : Adapted s b (b.bel h) D) :
    F.atlas.periods (p.deform h) = F.atlas.periods D := by
  classical
  simpa only [replace, if_true] using p.unique_plane m (p.replace h D a) hh

include m in
theorem adapted_point (t : Torelli F.fiber) {h : H} (hh : ‖h‖ ≤ 0.033) {D : Marked X}
    (a : Adapted s b (b.bel h) D) : (p.deform h).point = D.point :=
  F.atlas.equal (F.torelli t) _ _ (p.adapted_plane m hh a)

#print axioms Integrates.select
#print axioms unique_plane
#print axioms adapted_point
end Structures
end
end Bolza.Geo
