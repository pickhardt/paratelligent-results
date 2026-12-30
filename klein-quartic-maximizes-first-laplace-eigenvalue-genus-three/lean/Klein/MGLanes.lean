import MGStraighten

/-! # From actual angular tracks to the normalized annular data -/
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
namespace Tracks
variable (b : Tracks a c q rank) (named : Primitive.Named g c q) (m : Match a g c q rank)


def lanes (named : Primitive.Named g c q) (m : Match a g c q rank) : Lanes a c q rank where
  chart := b.straight
  lift := b.angular
  time := b.time
  cont _ _ _ _ _ := by unfold angular;fun_prop
  agree _ _ _ _ _ := by simp [angular]
  actual := b.observe named m

theorem read (p t : ℕ) : (b.lanes named m).turns t p = b.turns t p := by
  simp [Lanes.turns,lanes,angular,Int.floor_add_intCast]

def travel (f : ℕ → Fin 7) (t : ℕ) : Lift := fun p => base (f t) + 2*b.turns t p

theorem travel_eq (f : ℕ → Fin 7) (t : ℕ) :
    (b.lanes named m).travel f b.turns t = b.travel f t := by
  funext p
  simp [Lanes.travel,travel,b.read named m]

theorem turns_eq (f : ℕ → Fin 7) (t : ℕ) :
    spin (f t) (b.travel f t) = b.turns t := by
  funext p
  simp only [spin,travel]
  omega

#print axioms lanes
#print axioms travel_eq
end Tracks
end Paving
end
end Klein.Pants.Weave
