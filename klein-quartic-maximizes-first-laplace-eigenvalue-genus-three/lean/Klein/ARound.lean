import MCRibbon

/-! # The actual boundary walks of a crossing triple
The determinant sign and the incoming bit determine a unique outgoing
bit. Hence a three-step boundary is a cyclic shift of exactly one of
the two canonical triangles. The six-edge circuit uses every arc. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Marks
variable (m : Marks a i j k)

theorem step_unique {d : Bool} {x y : Arc} (h : m.actualStep d x y) :
    y = m.after d x := by
  have e := h.2.2.trans (m.jump d x).symm
  rw [Cross.handed,Cross.handed] at e
  have c : ∀ a b t u : Bool, (a ^^ b ^^ u) = (a ^^ t ^^ u) → b = t := by decide
  have b := c _ _ _ _ e
  apply Prod.ext h.1
  simp only [backwards,h.1] at b
  change (y.2 ^^ m.swap (x.1+1)) = ((m.after d x).2 ^^ m.swap (x.1+1)) at b
  exact (show ∀ a b t : Bool, (a ^^ t) = (b ^^ t) → a = b by decide) _ _ _ b

theorem orbit {d : Bool} {w : List Arc} (h : m.boundary d w) :
    circuit m.code d w = true := by
  apply decide_eq_true
  have eq (s t : List Arc) (h : List.Forall₂ (m.actualStep d) s t) :
      s.map (m.after d) = t := by
    induction h with
    | nil => rfl
    | cons e _ ih => rw [List.map_cons,ih,← m.step_unique e]
  exact eq _ _ h

theorem canonical_tri {w : List Arc} (n : w.length = 3)
    (h : m.boundary m.faceDir w) : ∃ b, w.Perm (m.tri b) := by
  have u : ∀ (q : Code) (x : Arc),
      ∃ b, [x,next q (hand q) x,next q (hand q) (next q (hand q) x)].Perm (A q (hand q) b) := by
    decide +kernel
  have g : m.faceDir = hand m.code := (sameHand _ _).symm
  match w with
  | [x,y,z] =>
    have r : [next m.code m.faceDir x,next m.code m.faceDir y,next m.code m.faceDir z] = [y,z,x] :=
      of_decide_eq_true (m.orbit h)
    simp only [List.cons.injEq,and_true] at r
    unfold tri
    rw [← r.2.1,← r.1,g]
    exact u m.code x
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n

theorem separate : ¬ (m.tri true).Perm (m.tri false) := by
  exact (show ∀ (q : Code) (d : Bool), ¬(A q d true).Perm (A q d false) by decide +kernel)
    m.code m.faceDir

theorem hex_perm : m.six.Perm canonical := (cover _ _).2

theorem short_trace (b : Bool) : m.boundary m.faceDir (m.tri b) :=
  m.belongs _ _ ((trace_iff _ _ _).mpr (sameHand _ _).symm)

theorem long_trace : m.boundary (!m.faceDir) m.six.reverse := by
  obtain ⟨d,e,_,p⟩ := trace m.code
  rw [m.direction d false e] at p
  exact m.belongs _ _ p

#print axioms canonical_tri
end Marks
end
end Klein.Primitive.Lifted.Darts
