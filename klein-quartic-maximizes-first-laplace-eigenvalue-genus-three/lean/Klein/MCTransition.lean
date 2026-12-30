import MCSigns
/-! # Arc directions and the two sector choices

In general position the bit of an arc says whether to traverse its
carrier backwards. At concurrence there is a second choice. Orient
the three carriers so the zero-length pieces form a single face.
This avoids dependence on the arbitrary orientation of each curve. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def hand (q : Code) := q.1 ^^ q.2.1 ^^ q.2.2

def changes (q : Code) (collapse : Bool) : Code :=
  if collapse then (false,q.1 ^^ hand q,q.2.2 ^^ hand q) else (false,false,false)

def labeled (q : Code) (collapse : Bool) : Code :=
  if collapse then (hand q,hand q,hand q) else q

theorem trace_iff : ∀ (q : Code) (d x : Bool),
    circuit q d (A q d x) = true ↔ d = hand q := by decide +kernel

theorem consistent : ∀ (q : Code) (c d x : Bool) (t : Fin 3),
    let m := changes q c
    let y := next (labeled q c) d (t,x)
    ((x ^^ e m t) ^^ (y.2 ^^ e m y.1) ^^ e q t) = d := by decide +kernel

theorem sameHand : ∀ (q : Code) (c : Bool), hand (labeled q c) = hand q := by decide +kernel

theorem constant : ∀ q : Code, A (labeled q true) (hand q) true =
    [(0,true),(1,true),(2,true)] := by decide +kernel

namespace Marks

variable (m : Marks a i j k)
def collapse := decide (m.I.r = m.I.s ∧ m.J.r = m.J.s ∧ m.K.r = m.K.s)
def code := labeled m.raw m.collapse
def faceDir := hand m.raw
def swap (t : Fin 3) := e (changes m.raw m.collapse) t
def backwards (x : Arc) := x.2 ^^ m.swap x.1
def after (d : Bool) := next m.code d

theorem jump (d : Bool) (x : Arc) :
    decide ((m.crossing x.1).signed (m.backwards x) (m.backwards (m.after d x)) < 0) = d := by
  rw [Cross.handed, m.signAt]
  exact consistent m.raw m.collapse d x.2 x.1

theorem direction (d x : Bool) (h : circuit m.code d (A m.code d x) = true) :
    d = m.faceDir := ((trace_iff _ _ _).mp h).trans (sameHand _ _)

theorem collapsedWidth (h : m.collapse = true) :
    ((A m.code m.faceDir true).map m.width).sum = 0 := by
  rw [code,h,faceDir,constant]
  obtain ⟨p,q,r⟩ := of_decide_eq_true h
  simp [width,Interval.width,arc,p,q,r]

theorem order (d : Bool) (x : Arc) :
    m.backwards (m.after d x) = (m.backwards x ^^ (e m.raw x.1 ^^ d)) := by
  have e := m.jump d x
  rw [Cross.handed,m.signAt] at e
  have r : ∀ a b c d : Bool, (a ^^ b ^^ c) = d → b = (a ^^ (c ^^ d)) := by decide
  exact r _ _ _ _ e

#print axioms jump
#print axioms collapsedWidth
end Marks

end Darts
end
end Klein.Primitive.Lifted
