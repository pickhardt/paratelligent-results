import MCSectors
/-! # The six paths on the primitive geodesics -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def advance (r t : ℝ) (b : Bool) := if b then r + -t else r+t

namespace Marks
variable (m : Marks a i j k)

def carrier (t : Fin 3) := if t=0 then i else if t=1 then j else k
def interval (t : Fin 3) : Interval (l (carrier (i:=i) (j:=j) (k:=k) t)) := by
  unfold carrier
  split
  · exact m.I
  split
  · exact m.J
  · exact m.K

def atTime (x : Arc) (s : ℝ) := advance (m.interval x.1).r s (m.backwards x)
def pathAt (x : Arc) (s : ℝ) :=
  a.path (carrier (i:=i) (j:=j) (k:=k) x.1) (m.atTime x s)

theorem widthAt (t : Fin 3) (b : Bool) : m.width (t,b) = (m.interval t).width b := by
  fin_cases t <;> rfl

theorem swapped (t : Fin 3) (h : m.swap t = true) :
    (m.interval t).r = (m.interval t).s := by
  cases e : m.collapse with
  | false =>
    rw [swap,e] at h
    fin_cases t <;> exact (Bool.false_ne_true h).elim
  | true =>
    obtain ⟨u,v,w⟩ := of_decide_eq_true e
    fin_cases t
    · exact u
    · exact v
    · exact w

theorem exitAt (x : Arc) :
    m.pathAt x (m.width x) =
    a.path (carrier (i:=i) (j:=j) (k:=k) x.1) (m.interval x.1).s := by
  obtain ⟨t,b⟩ := x
  let n := carrier (i:=i) (j:=j) (k:=k) t
  let u := m.interval t
  rw [pathAt,atTime,widthAt]
  change a.path n (advance u.r (u.width b) (b ^^ m.swap t)) = a.path n u.s
  cases h : m.swap t with
  | false =>
    cases b
    · exact a.toFamily.forward n u.r u.s
    · exact a.toFamily.back n u.r u.s
  | true =>
    have e : u.r = u.s := m.swapped t h
    cases b
    · simp [advance, Interval.width, arc, e, ← sub_eq_add_neg, (a.primitive n).sub_eq, n]
    · simp [advance, Interval.width, arc, e]

theorem connects (x : Arc) (b : Bool) :
    m.pathAt x (m.width x) = m.pathAt (x.1+1,b) 0 := by
  rw [m.exitAt,pathAt,atTime,show ∀ (r : ℝ) (b : Bool), advance r 0 b = r by
    intro r y;cases y <;> simp [advance]]
  obtain ⟨t,bit⟩ := x
  fin_cases t
  · exact (a.center m.base).2.2.2
  · exact (a.center m.apex).2.2.2.symm
  · exact (a.center m.side).2.2.2

theorem consecutive (d : Bool) (x : Arc) :
    m.pathAt x (m.width x) = m.pathAt (m.after d x) 0 :=
  m.connects x (m.after d x).2

#print axioms consecutive
end Marks

end Darts
end
end Klein.Primitive.Lifted
