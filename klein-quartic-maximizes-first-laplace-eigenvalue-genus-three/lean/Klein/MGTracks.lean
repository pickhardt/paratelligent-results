import MGCompare
/-! # Actual angular lifts at the two boundary circles

A pair of quadrilateral strands uses each cuff. On either end of
the sleeve cut the angular circle just before its first marked point.
The angular positions are not assumed to coincide at the two ends. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}

open Set

def order (q : Mark.L) (p : ℕ) := q.filter (fun t => cross t p)
def low (q : Mark.L) (p : ℕ) := (order q p).getD 0 0
def high (q : Mark.L) (p : ℕ) := (order q p).getD 1 0

def Two (c q : Mark.L) :=
  ∀ p ∈ c, low q p ∈ q ∧ high q p ∈ q ∧ low q p ≠ high q p ∧
    cross (low q p) p = true ∧ cross (high q p) p = true ∧
    ∀ t ∈ q, cross t p = true → t = low q p ∨ t = high q p

instance (c q : Mark.L) : Decidable (Two c q) := by unfold Two;infer_instance

theorem two (named : Primitive.Named g c q) : Two c q := by
  rcases named with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

structure Tracks (a : Surface l) (c q : Mark.L) (rank : ℕ → ℕ) where
  chart : ℕ → ℝ → ℝ → a.Point
  phase : ℕ → ℕ → ℝ → ℝ
  time : ℕ → ℕ → ℝ → ℝ
  cont : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ContinuousOn (phase p t) (Icc 0 1)
  actual : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ∀ s ∈ Icc (0:ℝ) 1,
    a.path (rank t) (time p t s) = chart p s (Int.fract (phase p t s))
  incoming : ∀ p ∈ c, Int.fract (phase p (low q p) 0) < Int.fract (phase p (high q p) 0)
  outgoing : ∀ p ∈ c, Int.fract (phase p (low q p) 1) < Int.fract (phase p (high q p) 1)

namespace Tracks
variable (b : Tracks a c q rank) (named : Primitive.Named g c q) (m : Match a g c q rank)

def turns (t p : ℕ) := ⌊b.phase p t 1⌋ - ⌊b.phase p t 0⌋
def coord (p t : ℕ) (s : ℝ) := b.phase p t s - ⌊b.phase p t 0⌋
def width (p : ℕ) (s : ℝ) := b.coord p (high q p) s - b.coord p (low q p) s

theorem reduce (p t : ℕ) (s : ℝ) :
    Int.fract (b.coord p t s) = Int.fract (b.phase p t s) := by
  unfold coord
  rw [sub_eq_add_neg,←Int.cast_neg,Int.fract_add_intCast]

include named m in
theorem avoid (p : ℕ) (hp : p ∈ c) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (k : ℤ) :
    b.width p s ≠ k := by
  obtain ⟨hl,hr,ne,cr,cr',_⟩ := two named p hp
  intro e
  have h : Int.fract (b.phase p (high q p) s) = Int.fract (b.phase p (low q p) s) := by
    rw [←b.reduce,←b.reduce,show b.coord p (high q p) s = b.coord p (low q p) s + k
        from by unfold width at e;linarith only [e],Int.fract_add_intCast]
  have qg := (layoutFacts m.layout).2.2.2.1
  have d : rank (low q p) ≠ rank (high q p) := fun a => ne (m.inject (qg hl) (qg hr) a)
  have v := (a.incidence _ _ d).mpr (show ∃ r t,
      a.path (rank (low q p)) r = a.path (rank (high q p)) t from
      ⟨_,_,(b.actual p hp _ hl cr s hs).trans (by rw [b.actual p hp _ hr cr' s hs,h])⟩)
  exact (Nat.ne_of_gt v) (m.disjoint hl hr)

#print axioms avoid
end Tracks
end Paving
end
end Klein.Pants.Weave
