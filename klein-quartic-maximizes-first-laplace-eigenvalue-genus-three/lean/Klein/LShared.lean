import LQuotient
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

variable {l : ℕ → ℝ} {U : Primitive.Lifted.Cover l}
  {lam a b c : ℝ} {W : Primitive.Weak lam U.Point}

/-- Every projection is the same universal covering expressed in
a frame at a point. The bijections enumerate full periods and squares. -/
structure Unfolding (U : Primitive.Lifted.Cover l)
    {W : Primitive.Weak lam U.Point} (A : Area W) (a b c : ℝ) where
  volume : @Volume l U A.measurable A.μ
  marks : U.Point → Marks
  axes : Axes a b c
  cylinder : Fin 3 → Frame U
  crossing : Tag → Frame U
  single : ∀ i, ∀ᵐ x ∂A.μ, BijOn ((marks x).stripPt (sizes a b c i)) ((marks x).onAxis i)
    {p | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc 0 (sizes a b c i) ∧
      (cylinder i).map (Fermi.plane p.1 p.2) = x}
  pair : ∀ t, ∀ᵐ x ∂A.μ, BijOn ((marks x).pairPt t) ↑((marks x).lifts.retain t)
    {p | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc (-2.5:ℝ) 2.5 ∧
      (crossing t).map (spatial (axes t.1) p.1 p.2) = x}
  boundary : Dirichlet A (sheets (fun x => (marks x).lifts))

def Unfolding.realize {A : Area W} (Z : Unfolding U A a b c)
    (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l) :
    Realization A (l 0) a b c := by
  letI := A.measurable
  let P := Z.volume.project sys sorted
  exact ⟨⟨Z.marks,Z.axes,fun i => P (Z.cylinder i),fun t => P (Z.crossing t),
    Z.single,Z.pair⟩,Z.boundary⟩

#print axioms Unfolding.realize

end Patches
end
end Klein.Spline.Deck
