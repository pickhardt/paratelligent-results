import DReflect

/-! # Corner geometry

The two incident spacelike normals are orthogonal. Hence the two
reflections commute, and each preserves the other support coordinate.
-/

namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

namespace Spacelike

def dot (n m : Spacelike) := n.x * m.x + n.y * m.y - n.t * m.t

theorem dot_symm (n m : Spacelike) : n.dot m = m.dot n := by
  unfold dot
  ring

theorem mirror_invariant (n m : Spacelike) (p : UnitVector) (h : n.dot m = 0) :
    n.eval (m.mirror p) = n.eval p := by
  unfold dot at h
  simp only [eval,mirror]
  linear_combination -2 * (m.x * p.x + m.y * p.y - m.t * p.time) * h

theorem mirror_commute (n m : Spacelike) (p : UnitVector) (h : n.dot m = 0) :
    n.mirror (m.mirror p) = m.mirror (n.mirror p) := by
  have k := mirror_invariant n m p h
  have l := mirror_invariant m n p ((dot_symm m n).trans h)
  simp only [mirror] at k l
  apply vector_ext <;> simp only [mirror,k,l] <;> ring

end Spacelike

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem normal_perp (i : Fin 6) :
    (normal a b c i).dot (normal a b c (i+1)) = 0 := by
  have k : (normal a b c 3).dot (normal a b c 4) = 0 := by
    apply mul_right_cancel₀ (sinh_pos_iff.mpr hc).ne'
    simp [Spacelike.dot,normal,-mul_eq_zero]
    linear_combination -sinh b * back_top ha hb hc -
      cosh b * sinh a * crossing_sine ha hb hc
  fin_cases i
  · change (normal a b c 0).dot (normal a b c 1) = 0
    simp [Spacelike.dot,normal]
  · change (normal a b c 1).dot (normal a b c 2) = 0
    simp [Spacelike.dot,normal]
  · change (normal a b c 2).dot (normal a b c 3) = 0
    simp [Spacelike.dot,normal]
    ring
  · exact k
  · change (normal a b c 4).dot (normal a b c 5) = 0
    simp [Spacelike.dot,normal]
    ring
  · change (normal a b c 5).dot (normal a b c 0) = 0
    simp [Spacelike.dot,normal]

theorem adjacent_perp (i j : Fin 6) (h : j = i+1 ∨ i = j+1) :
    (normal a b c i).dot (normal a b c j) = 0 := by
  rcases h with rfl | rfl
  · exact normal_perp ha hb hc _
  · rw [Spacelike.dot_symm]
    exact normal_perp ha hb hc _

theorem adjacent_invariant (i j : Fin 6) (h : j = i+1 ∨ i = j+1) (p : UnitVector) :
    support a b c i (reflection a b c j p) = support a b c i p := by
  rw [← normal_eval,← normal_eval]
  exact Spacelike.mirror_invariant _ _ p (adjacent_perp ha hb hc i j h)

theorem adjacent_commute (i j : Fin 6) (h : j = i+1 ∨ i = j+1) (p : UnitVector) :
    reflection a b c i (reflection a b c j p) =
      reflection a b c j (reflection a b c i p) :=
  Spacelike.mirror_commute _ _ p (adjacent_perp ha hb hc i j h)

#print axioms adjacent_invariant
#print axioms adjacent_commute
end
end Klein.Hexagonal
