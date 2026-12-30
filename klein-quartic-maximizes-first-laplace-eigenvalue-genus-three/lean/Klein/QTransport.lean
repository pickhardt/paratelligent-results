import QIRecover
import QCenter
import QPullback

/-! Only projective equality along a real diameter is needed to identify
the action on differentials. The derivative of the choice of lift drops out. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

def Carries (a : Triangulation H μ ν g) (b : Disks d) (k : Symmetry.G) (A : M) :=
  ∀ x, ∀ᶠ t in 𝓝 (0:ℝ), SamePoint (facePath d b.P (a.move slides k x) t)
    (paint A (orientTriple (item k).sign (facePath d b.P x t)))

structure Sides (a : Triangulation H μ ν g) (b : Disks d) where
  side : Tiles.Atlas.Wall → M
  maps : ∀ (w : Tiles.Atlas.Wall) k, item k = Column.side w → Carries a b k (side w)

theorem Carries.transport {b : Disks d} {k : Symmetry.G} (r : Automorphism)
    (h : Carries a b k r.A) (x : S) :
    b.forms.v (a.move slides k x) =
      paint r.normalized (orientTriple (item k).sign (b.forms.v x)) := by
  let y := a.move slides k x
  let e := (item k).sign
  have jt := turned (b.frame x) e
  have tr := jt.transform r.det_ne r.equation
  have path := ((b.direction x).orient e).linear r.normalized
  obtain ⟨α,c,hα,hp,hv⟩ := (b.direction y).related path tr.ne
    ((h x).mono (fun _ t => r.same t))
  change b.p y = α • paint r.normalized (orientTriple e (b.p x)) at hp
  change b.v y = α • paint r.normalized (orientTriple e (b.v x)) +
    c • paint r.normalized (orientTriple e (b.p x)) at hv
  change canonical (b.p y) (b.v y) =
    paint r.normalized (orientTriple e (canonical (b.p x) (b.v x)))
  rw [hp,hv,←turned_value (b.frame x) e]
  simpa only [mul_one,one_smul] using jt.transport r.det_ne r.equation hα 1 c

namespace Sides
variable {b : Disks d} (r : Sides a b)
def auto (w : Tiles.Atlas.Wall) : Automorphism :=
  let k := (labelled_element (Tiles.Atlas.wall w)).choose
  b.recover a k (r.side w) (fun x =>
    (r.maps w k (labelled_element (Tiles.Atlas.wall w)).choose_spec x).self_of_nhds)

def walls : WallAction a b.forms.v where
  side w := (r.auto w).normalized
  change w k eq x := Carries.transport (r.auto w) (r.maps w k eq) x

end Sides
end
end Klein.Stability.Tiles.Triangulation
