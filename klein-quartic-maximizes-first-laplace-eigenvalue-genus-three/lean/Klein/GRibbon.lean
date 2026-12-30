import GHRibbon

/-! # From primitive geodesics and their ribbons to the binary graph

The six integral coordinates, curve intersections, normal cut laws,
and the individual boundary circuits determine the graph, its signed
entries, and the rank obstructions. No binary labelling is an input.
-/
namespace Klein
open Pf Pf.Homology Short
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

structure RibbonGeometry (lam : ℝ) (l : ℕ → ℝ) (torus : ℕ → ℕ → ℕ → Prop) where
  v : ℕ → Coordinates
  curves : CurveGeometry family v l (l 0)
  cuts : CutLaws lam l v curves.simple curves.meet
  plane : ℕ → ℕ → Plane curves.meet
  triples : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    curves.simple i → curves.simple j → curves.simple k →
    curves.meet i j = 1 → curves.meet k i = 1 → curves.meet k j = 1 →
    Nonempty (Ribbon l v curves.simple curves.meet (l i + l j + l k)
      (fun t => v i t + v j t + v k t) (Handle torus i j k)
      (Nonempty (Chord (plane i j) k (intersection (v k) (v i)) (intersection (v k) (v j)))))

namespace RibbonGeometry
variable {lam : ℝ} {l : ℕ → ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (g : RibbonGeometry lam l torus)

def label := Pf.Homology.label g.v
def matrix := Pf.Homology.matrix family g.v

def short (sorted : Monotone l) : ShortGeometry lam l torus where
  v := g.v
  curves := g.curves
  cut t _ := g.cuts.normal t
  plane := g.plane
  triples i hi j hj k hk si sj sk a b d := by
    obtain ⟨r⟩ := g.triples i hi j hj k hk si sj sk a b d
    have z : Null g.v [i,j,k] = (∀ t, (g.v i t + g.v j t + g.v k t) % 2 = 0) := by
      simp [Null,add_assoc]
    rw [z]
    exact r.outcome g.cuts sorted

theorem reduce (gap : 2.617 ≤ lam) (lo : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) :
    ShortData lam l g.label torus g.matrix ∧
    Pf.NoSeven (first19 g.label) ∧ Pf.AllEight (first19 g.label) g.matrix :=
  (g.short sorted).reduce gap lo sorted hi free

theorem exact_entry (gap : 2.617 ≤ lam) (lo : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) {i j : ℕ} (a : i < 19) (b : j < 19) :
    g.matrix (g.label i) (g.label j) = intersection (g.v i) (g.v j) :=
  (g.short sorted).exact_entry gap lo sorted hi free a b

#print axioms reduce
#print axioms exact_entry
end RibbonGeometry
end
end Klein
