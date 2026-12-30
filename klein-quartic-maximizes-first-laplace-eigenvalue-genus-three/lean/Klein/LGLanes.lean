import LGPeriod

/-! # Recording annular twists of the given primitives

Use angular coordinates modulo one. Coincidence of the normalized
angular endpoints gives the integral shift. A lift on an annulus
uses the actual parametric path of the corresponding primitive. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


open Strip Set
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}

structure Lanes (a : Surface l) (c q : Mark.L) (rank : ℕ → ℕ) where
  chart : ℕ → ℝ → ℝ → a.Point
  lift : ℕ → ℕ → ℝ → ℝ
  time : ℕ → ℕ → ℝ → ℝ
  cont : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ContinuousOn (lift p t) (Icc 0 1)
  agree : ∀ p ∈ c, ∀ t ∈ q, cross t p = true →
    Int.fract (lift p t 1) = Int.fract (lift p t 0)
  actual : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ∀ s ∈ Icc (0:ℝ) 1,
    a.path (rank t) (time p t s) = chart p s (Int.fract (lift p t s))

namespace Lanes
variable (b : Lanes a c q rank)

def turns (t p : ℕ) := ⌊b.lift p t 1⌋ - ⌊b.lift p t 0⌋

theorem endpoint {p t : ℕ} (hp : p ∈ c) (ht : t ∈ q) (h : cross t p = true) :
    b.lift p t 1 = b.lift p t 0 + b.turns t p := by
  have e := b.agree p hp t ht h
  unfold Int.fract at e
  rw [turns,Int.cast_sub]
  linarith only [e]

def sections : Sections a c q rank where
  chart i t z := b.chart i t (Int.fract z)
  periodic _ _ _ _ r k := by rw [Int.fract_add_intCast]
  lifts := b.lift
  regular p hp t ht h :=
    ⟨b.cont p hp t ht h,⟨_,b.endpoint hp ht h⟩,fun u hu => ⟨_,b.actual _ hp _ ht h u hu⟩⟩

/-- Quadrilaterals use the winding already recorded on the cut
annuli. Triangle tours have the odd offset between opposite feet. -/
def travel (circuit : ℕ → Fin 7) (triangle : ℕ → Lift) (t : ℕ) : Lift := fun p =>
  base (circuit t) + 2*(if t ∈ q then b.turns t p else triangle t p)

theorem legal (v : ℕ → Fin 7) (k : ℕ → Lift) (t : ℕ) :
    Legal c (v t) (b.travel v k t) := by
  intro p _
  unfold travel base
  split
  · exact ⟨_,add_comm _ _⟩
  · exact ⟨_,by rw [zero_add,two_mul]⟩

#print axioms sections
end Lanes

end
end Klein.Pants.Weave

