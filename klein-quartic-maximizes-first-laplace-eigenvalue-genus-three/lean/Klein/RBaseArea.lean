import RTrace
import RWindowLocal
import RTemplate
import RChoice

/-! A single chamber lies inside one centered disk. A trace bound makes
the disk injective, so the local area formula applies to the entire
chamber. The finite symmetry action then gives all faces and charts. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}


structure Template (r : Layout a) where
  o : S
  zero : a.label o = 0
  u : S → ℂ
  continuous : ContinuousOn u {x | a.label x = 0}
  maps : ∀ x, a.label x = 0 → u x ∈ closedBall (0:ℂ) 0.753
  position : ∀ x, a.label x = 0 → r.center x = r.site o (u x)
  injective : Set.InjOn u {x | a.label x = 0}
  area : ∀ E : Set S, IsCompact E → (∀ x ∈ E, a.label x = 0) →
    hyperbolicPatch (u '' E) ≤ μ E

namespace Template
variable {r : Layout a} (t : Template r)

theorem project (x : S) (hx : a.label x = 0) :
    r.proj x = r.window t.o (t.u x) := by
  have hz : ‖t.u x‖ < 1 := by
    have m := t.maps x hx
    rw [mem_closedBall,dist_zero_right] at m
    exact m.trans_lt (by norm_num)
  rw [r.window_in _ hz]
  apply Subtype.ext
  exact congrArg (fun z => projector (r.cover.disk.F z)) (t.position x hx)

include t in
theorem inject (tr : r.TraceBound) (x y : S) (hx : a.label x = 0)
    (hy : a.label y = 0) (e : r.proj x = r.proj y) : x = y := by
  rw [t.project x hx,t.project y hy] at e
  exact t.injective hx hy
    (r.window_injective (r.separated_of_trace tr) t.o (t.maps x hx) (t.maps y hy) e)

end Template

structure Volume (r : Layout a) [CompactSpace S] (h : r.Fundamental) where
  chart : Template r
  area : Measure KleinCurve
  [finite : IsFiniteMeasure area]
  mass : area.real Set.univ = 8 * Real.pi
  inv : ∀ k, MeasurePreserving (r.action h k) area area
  local_area : ∀ x, a.label x = 0 → ∀ z ∈ closedBall (0:ℂ) 0.753,
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ U → E ⊆ closedBall (0:ℂ) 0.753 →
        area (r.window x '' E) = hyperbolicPatch E

attribute [local instance] Volume.finite

namespace Volume
variable {r : Layout a} [CompactSpace S] {h : r.Fundamental} (v : Volume r h)

theorem base (tr : r.TraceBound) (x : S) (hx : a.label x = 0) :
    ∀ E : Set ℂ, IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
      v.area (r.window x '' E) = hyperbolicPatch E :=
  r.window_exact x v.area (r.window_injective (r.separated_of_trace tr) x)
    (v.local_area x hx)

theorem chamber (tr : r.TraceBound) (E : Set S) (c : IsCompact E)
    (l : ∀ x ∈ E, a.label x = 0) : v.area (r.proj '' E) ≤ μ E := by
  let t := v.chart
  have e : r.proj '' E = r.window t.o '' (t.u '' E) := by
    rw [Set.image_image]
    exact Set.image_congr fun x hx => t.project x (l x hx)
  have cu := c.image_of_continuousOn (t.continuous.mono (fun x hx => l x hx))
  have m : Set.MapsTo t.u E (closedBall (0:ℂ) 0.753) := fun x hx => t.maps x (l x hx)
  rw [e,v.base tr t.o t.zero _ cu m.image_subset]
  exact t.area E c l

variable [T2Space S] [BorelSpace S]

def faces (tr : r.TraceBound) : FaceArea a r.proj :=
  r.faceArea h v.area v.mass v.inv (v.chart.inject tr) (v.chamber tr)

def selection (tr : r.TraceBound) : Selection r :=
  Classical.choice (r.choose (v.faces tr) (r.all_windows h v.area v.inv (v.base tr)) h)

#print axioms faces
#print axioms selection
end Volume
end
end Klein.Stability.Tiles.Triangulation
