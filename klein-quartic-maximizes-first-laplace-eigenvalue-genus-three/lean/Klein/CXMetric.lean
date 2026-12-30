import CXClosure

/-! # The six boundary lengths and the six right angles

Write p and q for the endpoints of a side, r for the next corner.
In the hyperboloid model the tangent at q towards p is proportional
to p − ⟨p,q⟩ q. Hence the two tangents at q are orthogonal exactly
when ⟨p,r⟩ = ⟨p,q⟩ ⟨q,r⟩. The identities below use the actual six
vertices, with no assumption on the metric of a glued surface.
-/
namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 28000

theorem pair_east (s : ℝ) (p q : UnitVector) :
    pair (east s p) (east s q) = pair p q := by
  simp only [pair,east]
  linear_combination (p.time*q.time - p.x*q.x) * cosh_sq_sub_sinh_sq s

theorem pair_north (s : ℝ) (p q : UnitVector) :
    pair (north s p) (north s q) = pair p q := by
  simp only [pair,north,swap,east]
  linear_combination (p.time*q.time - p.y*q.y) * cosh_sq_sub_sinh_sq s

theorem pair_base (p : UnitVector) : pair base p = p.time := by simp [pair,base]
theorem base_pair (p : UnitVector) : pair p base = p.time := by simp [pair,base]

def sideLength (a b c : ℝ) : Fin 6 → ℝ :=
  ![a,crossing a b c,b,crossing b c a,c,crossing a c b]

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem side_pos (i : Fin 6) : 0 < sideLength a b c i := by
  fin_cases i
  · exact ha
  · exact crossing_pos ha hb c
  · exact hb
  · exact crossing_pos hb hc a
  · exact hc
  · exact crossing_pos ha hc b

theorem edge_pair (i : Fin 6) :
    pair (tile a b c i) (tile a b c (i+1)) = cosh (sideLength a b c i) := by
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases i
  · change pair (north a base) base = cosh a
    simp [pair,north,swap,east,base]
  · change pair base (east d base) = cosh d
    simp [pair,east,base]
  · change pair (east d base) (east d (north b base)) = cosh b
    rw [pair_east,pair_base]
    simp [north,swap,east,base]
  · change pair (east d (north b base)) (east d (north b (east (-f) base))) = cosh f
    rw [pair_east,pair_north,pair_base]
    simp [east,base]
  · change pair (east d (north b (east (-f) base))) (north a (east e base)) = cosh c
    rw [endpoint ha hb hc,pair_north,pair_east,base_pair]
    simp [north,swap,east,base]
  · change pair (north a (east e base)) (north a base) = cosh e
    rw [pair_north,base_pair]
    simp [east,base]

theorem across_corner (i : Fin 6) :
    pair (tile a b c i) (tile a b c (i+2)) =
      cosh (sideLength a b c i) * cosh (sideLength a b c (i+1)) := by
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases i
  · change pair (north a base) (east d base) = cosh a * cosh d
    simp [pair,north,swap,east,base]
  · change pair base (east d (north b base)) = cosh d * cosh b
    rw [pair_base]
    simp [north,swap,east,base]
  · change pair (east d base) (east d (north b (east (-f) base))) = cosh b * cosh f
    rw [pair_east,pair_base]
    simp [north,swap,east,base]
  · change pair (east d (north b base)) (north a (east e base)) = cosh f * cosh c
    rw [endpoint' ha hb hc,pair_east,pair_north,pair_base]
    simp [north,swap,east,base,f]
  · change pair (east d (north b (east (-f) base))) (north a base) = cosh c * cosh e
    rw [endpoint ha hb hc,pair_north,base_pair]
    simp [north,swap,east,base,e,mul_comm]
  · change pair (north a (east e base)) base = cosh e * cosh a
    rw [base_pair]
    simp [north,swap,east,base,mul_comm]

theorem right_angle (i : Fin 6) :
    pair (tile a b c i) (tile a b c (i+2)) =
      pair (tile a b c i) (tile a b c (i+1)) *
      pair (tile a b c (i+1)) (tile a b c (i+2)) := by
  rw [edge_pair ha hb hc i,show i + 2 = i + 1 + 1 by omega,edge_pair ha hb hc (i+1)]
  rw [show i + 1 + 1 = i + 2 by omega,across_corner ha hb hc]

theorem edge_distance (i : Fin 6) :
    invCosh (pair (tile a b c i) (tile a b c (i+1))) = sideLength a b c i := by
  rw [edge_pair ha hb hc,inverse_cosh (side_pos ha hb hc i).le]

#print axioms right_angle
#print axioms edge_distance
end
end Klein.Hexagonal
