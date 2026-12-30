import HCollars

/-! Quadrilateral strands are the marked tracks on the annulus.
For the other circuits a perpendicular in a pair of pants can differ
from the chosen arc by integral boundary turns. Record the difference
on the annulus, without moving either endpoint. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}

namespace Sleeve
variable (S : Sleeve C c q rank) (k : ℕ → Lift)

def adjustment (q : Mark.L) (k : ℕ → Lift) (t p : ℕ) : ℤ :=
  if t ∈ q then 0 else k t p

def adjust : Sleeve C c q rank where
  chart := S.chart
  time := S.time
  lift p t s := S.lift p t s + s * adjustment q k t p
  cont p hp t ht h := (S.cont p hp t ht h).add
    (continuousOn_id.mul continuousOn_const)
  actual p hp t ht h s hs := by
    simpa only [adjustment,if_pos ht,Int.cast_zero,mul_zero,add_zero] using
      S.actual p hp t ht h s hs

theorem ends (p t : ℕ) (s : ℝ) (hs : s = 0 ∨ s = 1) :
    Int.fract ((S.adjust k).lift p t s) = Int.fract (S.lift p t s) := by
  rcases hs with rfl|rfl <;> simp [adjust,Int.fract_add_intCast]

theorem sameOffset (p : ℕ) (s : ℝ) :
    (S.adjust k).offsetAt p s = S.offsetAt p s := by
  rw [offsetAt,S.ends k _ _ _ (Or.inl rfl),S.ends k _ _ _ (Or.inr rfl),offsetAt]

theorem newPhase (p t : ℕ) (s : ℝ) :
    (S.adjust k).phase p t s = S.phase p t s + s * adjustment q k t p := by
  rw [phase,S.sameOffset,phase,adjust]
  dsimp only
  ring

theorem newTurns (n : Primitive.Named g c q) (m : Match C.surface g c q rank) (t p : ℕ) :
    ((S.adjust k).tracks n m).turns t p = (S.tracks n m).turns t p + adjustment q k t p := by
  change ⌊(S.adjust k).phase p t 1⌋ - ⌊(S.adjust k).phase p t 0⌋ =
    ⌊S.phase p t 1⌋ - ⌊S.phase p t 0⌋ + adjustment q k t p
  rw [S.newPhase,S.newPhase,one_mul,zero_mul,add_zero,Int.floor_add_intCast]
  omega

/-- The integer for a triangle is prescribed by its normal form.
Quadrilateral turns remain those of the measured tracks. -/
def withTriangles (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (triangle : ℕ → Lift) :=
  S.adjust (fun t p => triangle t p - (S.tracks n m).turns t p)

theorem reads (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (triangle : ℕ → Lift) (t p : ℕ) :
    ((S.withTriangles n m triangle).tracks n m).turns t p =
      if t ∈ q then (S.tracks n m).turns t p else triangle t p := by
  rw [withTriangles,S.newTurns,adjustment]
  split <;> omega

#print axioms reads
end Sleeve

namespace CollarChart
variable (R : CollarChart) (B : Connector D c rank) (J : Frames a)
  (n : Primitive.Named g c q) (m : Match C.surface g c q rank) (triangle : ℕ → Lift)

def marked := (R.sleeve B J m).withTriangles n m triangle

theorem actualEndpoints {p t : ℕ} (hp : p ∈ c)
    (e : C.surface.meet (rank t) (rank p) = 1) (s : ℝ) (hs : s = 0 ∨ s = 1) :
    let S := R.marked B J n m triangle
    C.path (rank t) (S.time p t s) = S.chart p s (Int.fract (S.lift p t s)) := by
  dsimp only [marked,Sleeve.withTriangles]
  rw [Sleeve.ends _ _ _ _ _ hs]
  exact R.actual B J hp e s

#print axioms actualEndpoints
end CollarChart
end
end Klein.Pants.Weave.Paving
