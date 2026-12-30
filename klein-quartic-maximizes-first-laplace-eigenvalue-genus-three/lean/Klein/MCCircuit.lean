import MCPeriods
/-! # Reading the direction of any triangular or hexagonal circuit -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

theorem period_three : ∀ (q : Code) (d : Bool) (x : Arc),
    next q d (next q d (next q d x)) = x ↔ d = hand q := by decide +kernel

theorem triangle_dir {q : Code} {d : Bool} {w : List Arc} (n : w.length = 3)
    (h : circuit q d w = true) : d = hand q := by
  match w with
  | [x,y,z] =>
    have b : [next q d x,next q d y,next q d z] = [y,z,x] := of_decide_eq_true h
    simp only [List.cons.injEq,and_true] at b
    apply (period_three q d x).mp
    rw [b.1,b.2.1,b.2.2]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n

theorem hexagon_dir {q : Code} {d : Bool} {w : List Arc} (n : w.length = 6)
    (h : circuit q d w = true) (p : w.Perm canonical) : d = !(hand q) := by
  have nd : w.Nodup := p.nodup_iff.mpr (by decide)
  match w with
  | [x,y,z,u,v,r] =>
    have b : [next q d x,next q d y,next q d z,next q d u,next q d v,next q d r] =
        [y,z,u,v,r,x] := of_decide_eq_true h
    simp only [List.cons.injEq,and_true] at b
    have ne : d ≠ hand q := by
      intro e
      have a := (period_three q d x).mpr e
      rw [b.1,b.2.1,b.2.2.1] at a
      exact (List.nodup_cons.mp nd).1 (by rw [← a];simp)
    cases d <;> cases e : hand q <;> simp_all only [not_true_eq_false, Bool.not_false,
      Bool.not_true,ne_eq]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => simp at n

namespace Marks
variable (m : Marks a i j k)
def actualStep (d : Bool) (x y : Arc) :=
  y.1 = x.1+1 ∧ m.pathAt x (m.width x) = m.pathAt y 0 ∧
    decide ((m.crossing x.1).signed (m.backwards x) (m.backwards y) < 0) = d

/-- A closed list of arcs. Every continuation uses the common
endpoint and the correct side of the current oriented tangent. -/
def boundary (d : Bool) (w : List Arc) :=
  List.Forall₂ (m.actualStep d) w (w.rotate 1)

theorem belongs (d : Bool) (w : List Arc) (h : circuit m.code d w = true) :
    m.boundary d w := by
  have u : w.map (m.after d) = w.rotate 1 := of_decide_eq_true h
  rw [boundary,← u]
  clear h u
  induction w with
  | nil => exact .nil
  | cons x w ih => exact .cons ⟨rfl,m.consecutive d x,m.jump d x⟩ ih

#print axioms belongs
end Marks

end Darts
end
end Klein.Primitive.Lifted
