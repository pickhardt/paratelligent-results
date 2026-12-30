import MCPaths
/-! # A primitive for the integral edge cochains

Fix a lift to the abelian cover along every oriented geodesic.
The two endpoints of a parameter interval determine an increment.
The edge labels have no orientation modulo two, so store the
increment in the positive direction on each carrier. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

structure PrimitiveClass (a : Cycles l) where
  f : ℕ → ℝ → Coordinates
  period : ∀ n r, f n (r+l n) = f n r + a.v n

namespace PrimitiveClass
variable (p : PrimitiveClass a) (m : Marks a i j k)

def delta (n : ℕ) (r w : ℝ) (b : Bool) :=
  if b then p.f n r - p.f n (r + -w) else p.f n (r+w) - p.f n r

def edge (x : Arc) :=
  p.delta (Marks.carrier (i:=i) (j:=j) (k:=k) x.1)
    (m.interval x.1).r (m.width x) (m.backwards x)

theorem two (n : ℕ) (r w : ℝ) :
    p.delta n r w false + p.delta n r (l n - w) true = a.v n := by
  have u := p.period n (r + -(l n - w))
  rw [show r + -(l n - w) + l n = r + w by ring] at u
  simp only [delta,if_false,if_true,Bool.false_eq_true,u]
  abel

theorem total (t : Fin 3) :
    p.edge m (t,false) + p.edge m (t,true) =
      a.v (Marks.carrier (i:=i) (j:=j) (k:=k) t) := by
  let u := m.interval t
  let n := Marks.carrier (i:=i) (j:=j) (k:=k) t
  rw [edge,edge,m.widthAt,m.widthAt]
  change p.delta n u.r (u.width false) (false ^^ m.swap t) +
    p.delta n u.r (u.width true) (true ^^ m.swap t) = a.v n
  cases m.swap t
  · exact p.two n u.r (u.width false)
  · have h : u.width false = l n - u.width true := eq_sub_of_add_eq u.total
    rw [h,add_comm]
    exact p.two n u.r (u.width true)

def pattern : Pattern a i j k where
  code := m.code
  angle := m.angle
  pos := m.nonnegative
  chain := p.edge m
  first := p.total m 0
  second := p.total m 1
  third := p.total m 2

theorem turn_short (w : List Arc) :
    (p.pattern m).turn true w = m.rotations m.faceDir w := by
  simp only [Pattern.turn,pattern,Marks.rotations,if_true,← m.rotations_short]

theorem turn_long (w : List Arc) :
    (p.pattern m).turn false w = m.rotations (!m.faceDir) w := by
  simp only [Pattern.turn,pattern,Marks.rotations,Bool.false_eq_true,if_false,← m.rotations_long]
#print axioms pattern
#print axioms turn_short
#print axioms turn_long
end PrimitiveClass

end Darts
end
end Klein.Primitive.Lifted
