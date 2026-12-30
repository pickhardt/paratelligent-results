import CircuitBounds
import Mathlib.Data.Set.Finite.Lemmas

/-! # A separating cuff and the trace identity on a one-holed torus

Choose a triangular system of slopes with minimal sum of half-traces.
Flipping its longest slope bounds the largest half-trace by the product
of the other two. The Fricke identity then gives the systolic bound.
-/
namespace Klein.Short
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def height (t : ℝ × ℝ × ℝ) := t.1 + t.2.1 + t.2.2

/-- Half-traces of triples of simple slopes on the torus side of the cut.
The set is sorted within each triple. The flip need only record the sum
in the adjacent triangle, since the new order can change. -/
structure Fricke (S h : ℝ) where
  triples : Set (ℝ × ℝ × ℝ)
  exists_triangle : triples.Nonempty
  finite : ∀ b : ℝ, {t ∈ triples | height t ≤ b}.Finite
  ordered : ∀ x y z, (x,y,z) ∈ triples → cosh (S/2) ≤ x ∧ x ≤ y ∧ y ≤ z
  equation : ∀ x y z, (x,y,z) ∈ triples →
    cosh (h/2) = 1 + 4*x*y*z - 2*(x^2 + y^2 + z^2)
  flip : ∀ x y z, (x,y,z) ∈ triples → ∃ t ∈ triples, height t = x + y + (2*x*y - z)

namespace Fricke
variable {S h : ℝ} (a : Fricke S h)

theorem reduced : ∃ x y z, (x,y,z) ∈ a.triples ∧ z ≤ x*y := by
  obtain ⟨w,hw⟩ := a.exists_triangle
  obtain ⟨⟨x,y,z⟩,⟨mem,small⟩,least⟩ := Set.exists_min_image _ height (a.finite (height w))
    ⟨w,hw,le_rfl⟩
  obtain ⟨t,ht,e⟩ := a.flip x y z mem
  have r : height (x,y,z) ≤ height t := by
    rcases le_total (height t) (height w) with l|l
    · exact least t ⟨ht,l⟩
    · exact small.trans l
  rw [e] at r
  simp only [height] at r
  exact ⟨x,y,z,mem,by linarith only [r]⟩

private theorem cubic {x y z : ℝ} (hx : 1 ≤ x) (xy : x ≤ y) (yz : y ≤ z) (red : z ≤ x*y) :
    4 * (x - 1/2)^3 - 3 * (x - 1/2) ≤ 1 + 4*x*y*z - 2*(x^2 + y^2 + z^2) := by
  have p : 0 ≤ (z-y)*(2*x*y-z-y) :=
    mul_nonneg (by linarith only [yz]) (by linarith only [red,yz])
  have q : 0 ≤ (x-1)*(y^2-x^2) :=
    mul_nonneg (by linarith only [hx])
      (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hx]) xy 2))
  linarith only [p,q]

include a in
theorem bound : cosh (S/2) - 1/2 ≤ cosh (h/6) := by
  obtain ⟨x,y,z,m,red⟩ := a.reduced
  obtain ⟨lo,xy,yz⟩ := a.ordered x y z m
  have b := (cubic ((one_le_cosh _).trans lo) xy yz red).trans_eq (a.equation x y z m).symm
  rw [show h/2 = 3*(h/6) by ring,cosh_three_mul] at b
  by_contra! g
  let r := cosh (h/6)
  have r1 : 1 ≤ r := one_le_cosh _
  have t : r < x-1/2 := by unfold r;linarith only [lo,g]
  have d : 0 < 4*((x-1/2)^2 + (x-1/2)*r + r^2) - 3 := by
    nlinarith only [r1,t,sq_nonneg (x-1/2),sq_nonneg (r-1),
      mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) (r1.trans t.le))
        (le_trans (by norm_num) r1)]
  have k := mul_pos (sub_pos.mpr t) d
  unfold r at k
  linarith only [b,k]

#print axioms bound
end Fricke
end
end Klein.Short
