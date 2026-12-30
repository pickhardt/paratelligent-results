import MWCover
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

variable [MeasurableSpace C.Point] {μ : Measure C.Point} (B : Geometry C μ)
variable {i j k : ℕ} {x : C.Point}

namespace Hit
variable (w : Hit C i j k) (ne : i ≠ j) (z : support l i j k)

def key (p : Plane) :=
  (reduce C i w.s (w.normal1 ne z p),reduce C j w.t (w.normal2 ne z p))

omit [MeasurableSpace C.Point] in
theorem inj : Function.Injective (w.key ne z) := by
  intro p q eq
  have h : (w.normal1 ne z p).1 = (w.normal1 ne z q).1 :=
    congrArg (fun r : Plane × Plane => r.1.1) eq
  have g : (w.normal2 ne z p).1 = (w.normal2 ne z q).1 :=
    congrArg (fun r : Plane × Plane => r.2.1) eq
  rw [first,first] at h
  rw [second,second] at g
  exact Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (twice _)) h) g

abbrev targets (x : C.Point) :=
  (squareGrid (w.axes ne z) (B.sys 0) z).points (B.proj w.node) x

theorem lands {p : Plane} (hp : p ∈ w.targets B ne z x) :
    w.key ne z p ∈ (B.A i z.2.1 x) ×ˢ (B.A j z.2.2 x) := by
  rw [targets,Grid.mem] at hp
  have a : p.1 ∈ band := hp.1.1
  have b : p.2 ∈ band := hp.1.2
  have c : w.node.map (spatial (w.axes ne z) p.1 p.2) = x := hp.2
  refine Finset.mem_product.mpr ⟨B.hit z.2.1 w.s (w.normal1 ne z p) ?_ ?_,
    B.hit z.2.2 w.t (w.normal2 ne z p) ?_ ?_⟩
  · rw [first]
    exact abs_le.mp (le_of_eq_of_le (flip_abs _ _) (abs_le.mpr a))
  · exact (w.origin ne z _ _ rfl rfl).trans c
  · rwa [second]
  · exact (w.origin ne z _ _ w.same.symm rfl).trans c

#print axioms lands
#print axioms inj
end Hit

end Window
end
end Klein.Spline.Deck.Patches
