import FourteenRankCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Signed diamonds from straight lifts

Put two crossing lifts on the coordinate axes in an affine Klein chart.
The opposite vertices of a diamond lift to chords meeting both axes.
Disjointness forces each lifted chord to lie entirely on one side of
the other. This also treats a chord through the origin.
-/
namespace Klein.Short
open Pf.Homology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

/-- The only convexity needed is along a segment between the two axes. -/
structure Plane (meet : ℕ → ℕ → ℕ) where
  domain : ℝ → ℝ → Prop
  segment : ∀ x y, domain x 0 → domain 0 y → ∀ t ∈ Icc (0:ℝ) 1,
    domain ((1-t)*x) (t*y)
  lies : ℕ → ℝ → ℝ → Prop
  projects : ∀ i j, i ≠ j → ∀ x y, lies i x y → lies j x y → 0 < meet i j

variable {meet : ℕ → ℕ → ℕ} {P : Plane meet}

/-- An oriented geodesic with signed incidences u,v on the two axes.
The defining covector evaluates on the axis directions with those signs. -/
structure Chord (P : Plane meet) (i : ℕ) (u v : ℤ) where
  x : ℝ
  y : ℝ
  left : P.domain x 0
  right : P.domain 0 y
  a : ℝ
  b : ℝ
  signA : 0 < (u:ℝ)*a
  signB : 0 < (v:ℝ)*b
  line : a*x = b*y
  lies : ∀ r s, P.domain r s → a*r + b*s = a*x → P.lies i r s

private theorem same_side (f : ℝ → ℝ) (h : Continuous f)
    (n : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) : 0 < f 0 * f 1 := by
  have cancel : 0 ∉ f '' Icc (0:ℝ) 1 := by
    rintro ⟨t,ht,e⟩
    exact n t ht e
  rcases lt_or_gt_of_ne (n 0 (by simp)) with a|a
  · refine mul_pos_of_neg_of_neg a (lt_of_not_ge (fun b => cancel ?_))
    exact intermediate_value_Icc zero_le_one h.continuousOn ⟨a.le,b⟩
  · refine mul_pos a (lt_of_not_ge (fun b => cancel ?_))
    exact intermediate_value_Icc' zero_le_one h.continuousOn ⟨b,a.le⟩

namespace Chord
variable {i j : ℕ} {u v w z : ℤ} (A : Chord P i u v) (B : Chord P j w z)

theorem product_sign (ne : i ≠ j) (disj : meet i j = 0) :
    0 < (u:ℝ)*v*((B.x - A.x)*(B.y - A.y)) := by
  let f (t : ℝ) := A.a*((1-t)*B.x) + A.b*(t*B.y) - A.a*A.x
  have p : 0 < f 0 * f 1 := by
    apply same_side f (by unfold f; fun_prop)
    intro t ht h
    have m := P.segment _ _ B.left B.right t ht
    have k := P.projects i j ne _ _ (A.lies _ _ m (sub_eq_zero.mp h))
      (B.lies _ _ m (by linear_combination -t * B.line))
    omega
  have e : f 0 = A.a * (B.x - A.x) := by unfold f;ring
  have d : f 1 = A.b * (B.y - A.y) := by unfold f;linear_combination -A.line
  rw [e,d] at p
  have m := mul_pos (mul_pos A.signA A.signB) p
  have r : 0 < (u:ℝ)*v*((B.x - A.x)*(B.y - A.y)) * (A.a*A.b)^2 := by
    convert m using 1
    ring
  exact pos_of_mul_pos_left r (sq_nonneg _)

include A B in
theorem sign_product (ne : i ≠ j) (disj : meet i j = 0) (disj' : meet j i = 0) :
    0 < u*v*(w*z) := by
  have h := mul_pos (A.product_sign B ne disj) (B.product_sign A ne.symm disj')
  have k : 0 < ((u:ℝ)*v*((w:ℝ)*z))*((B.x-A.x)*(B.y-A.y))^2 := by
    convert h using 1
    ring
  exact_mod_cast pos_of_mul_pos_left k (sq_nonneg _)

include A B in
theorem diamond (ne : i ≠ j) (disj : meet i j = 0) (disj' : meet j i = 0)
    (a : u.natAbs = 1) (b : v.natAbs = 1) (c : w.natAbs = 1) (d : z.natAbs = 1) :
    u*z = v*w := by
  have h := A.sign_product B ne disj disj'
  have hu : u = 1 ∨ u = -1 := by omega
  have hv : v = 1 ∨ v = -1 := by omega
  have hw : w = 1 ∨ w = -1 := by omega
  have hz : z = 1 ∨ z = -1 := by omega
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num at h ⊢

#print axioms diamond
end Chord
end
end Klein.Short
