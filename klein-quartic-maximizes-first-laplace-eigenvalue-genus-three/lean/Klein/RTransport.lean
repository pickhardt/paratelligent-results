import RForms
import RSeamArea

/-! The action on canonical coordinates follows from naturality of the
marked disks. Reversing labels conjugate the coefficient of a one-form. -/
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

theorem orient_twice (e : Bool) (p : Triple) : orientTriple e (orientTriple e p) = p := by
  funext i
  cases e <;> simp [orientTriple,direct_value]

theorem SamePoint.turn {p q : Triple} (h : SamePoint p q) (e : Bool) :
    SamePoint (orientTriple e p) (orientTriple e q) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨direct e r,(map_ne_zero_iff _ (direct e).injective).mpr hr,?_⟩
  funext i
  simp only [orientTriple,Pi.smul_apply,smul_eq_mul,direct_mul]

theorem SamePoint.paintBy {p q : Triple} (h : SamePoint p q) (A : M) :
    SamePoint (paint A p) (paint A q) := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r,hr,paint_smul A r q⟩

structure MarkedDisks (a : Triangulation H μ ν g) (b : Disks d) : Prop where
  sign : d.orientation = a.light
  motion : ∀ k, Continuous (a.move slides k)
  point : ∀ k x z, d.pt (a.move slides k x) z = a.move slides k (d.pt x z)
  turn : ∀ k x z, b.turn (a.move slides k x) z = b.turn x z

namespace MarkedDisks
variable {b : Disks d} (r : MarkedDisks a b)

def transported (k : Symmetry.G) (i : Fin 3) : DifferentialForm b where
  value x := direct (item k).sign (b.forms.v (a.move slides k x) i)
  continuous := (direct _).toContinuousLinearEquiv.continuous.comp
    ((b.forms.continuous i).comp (r.motion k))
  localValue x := b.forms.localForm (a.move slides k x) i
  hol x := b.forms.holo _ i
  change x z hz := by
    have h := b.forms.change (a.move slides k x) z hz i
    rw [r.point k x z] at h
    have s : b.forms.scale (a.move slides k x) z = b.forms.scale x z := by
      change scaleAt z (b.turn _ z) = scaleAt z (b.turn _ z)
      rw [r.turn]
    rw [s,r.sign,a.move_light] at h
    rw [r.sign]
    refine Eq.trans ?_ h
    cases (item k).sign <;> cases a.light x <;> simp [direct_value]

variable [CompactSpace S] (seam : Meets b)
include r seam in
theorem matrix (k : Symmetry.G) :
    ∃ A, ∀ x, b.forms.v (a.move slides k x) =
      paint A (orientTriple (item k).sign (b.forms.v x)) := by
  choose c hc using fun i => (r.transported k i).linear seam
  refine ⟨fun i j => direct (item k).sign (c i j),?_⟩
  intro x
  funext i
  have e := congrArg (direct (item k).sign) (hc i x)
  simp only [transported,map_sum,direct_mul] at e
  cases w : (item k).sign <;> simp [w,paint,orientTriple,direct_value] at e ⊢ <;> exact e

omit [CompactSpace S] in
include r in
theorem paths {k : Symmetry.G} {A : M}
    (h : ∀ x, b.forms.v (a.move slides k x) =
      paint A (orientTriple (item k).sign (b.forms.v x))) :
    Carries a b k A := by
  intro x
  filter_upwards [(_root_.Metric.isOpen_ball.mem_nhds
    (show (0:ℝ) ∈ _root_.Metric.ball 0 1 by simp))] with t ht
  have small : (t:ℂ) ∈ _root_.Metric.ball 0 1 := by
    simpa [_root_.Metric.mem_ball] using ht
  have e (y : S) : SamePoint (b.forms.v (d.pt y t)) (facePath d b.P y t) :=
    (b.center_lift _).trans (b.projected_point y t small)
  have m := e (a.move slides k x)
  rw [r.point,h] at m
  exact m.symm.trans (((e x).turn _).paintBy A)

def sides (r : MarkedDisks a b) (seam : Meets b) : Sides a b where
  side w := (r.matrix seam (labelled_element (Tiles.Atlas.wall w)).choose).choose
  maps w k e := by
    have eq : k = (labelled_element (Tiles.Atlas.wall w)).choose :=
      Symmetry.Projective.item_inj (e.trans (labelled_element (Tiles.Atlas.wall w)).choose_spec.symm)
    subst k
    exact r.paths (r.matrix seam _).choose_spec

#print axioms sides

end MarkedDisks
end
end Klein.Stability.Tiles.Triangulation
