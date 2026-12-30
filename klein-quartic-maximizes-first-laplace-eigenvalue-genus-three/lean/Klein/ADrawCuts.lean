import ADrawSleeve
import ADrawSign

/-! Geometric cutting data from lifted tile endpoints, unnormalized
angular coordinates and the crossing signs of seven representatives.
All thirteen non-cuffs use the circuit prescribed by their support. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}


def representative (n : Primitive.Named g c q) (j : Fin 7) :=
  Classical.choose ((routeFacts n).1 j)

theorem repFacts (n : Primitive.Named g c q) (j : Fin 7) :
    representative n j ∈ g ∧ representative n j ∉ c ∧
      circuitOf c (representative n j) = j :=
  Classical.choose_spec ((routeFacts n).1 j)

def ChecksDirection (n : Primitive.Named g c q) (w : Traversals B T z g) : Prop :=
  ∀ j : Fin 7, (w (representative n j) (repFacts n j).1 (repFacts n j).2.1).Directed

/-- The alternatives permit direct signs, or the three oriented boundary
balances and only one transverse sign per representative. -/
def DirectionData (n : Primitive.Named g c q) (w : Traversals B T z g) : Prop :=
  ChecksDirection n w ∨ (Routing.Balanced B ∧
    ∀ j : Fin 7, (w (representative n j) (repFacts n j).1 (repFacts n j).2.1).AtOne)

theorem orientation (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (w : Traversals B T z g) (h : DirectionData n w) : w.Oriented := by
  intro j
  have t := repFacts n j
  refine ⟨_,t.1,t.2.1,t.2.2,?_⟩
  rcases h with d|⟨e,d⟩
  · exact d j
  · exact Traverse.directedOf _ n m t.1 t.2.1 e (d j)

structure Blueprint (C : Cycles l) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  deck : Weave.Deck C.surface
  frame : Anchored deck
  connector : Connector deck c rank
  panels : ∀ j : Fin 7, Panels connector x (Strip.index j)
  flip : Flip connector
  sleeve : Sleeve C c q rank
  walk : Traversals connector (sleeve.tracks n m) frame.coding g
  sign : DirectionData n walk
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

def Blueprint.drawing {n : Primitive.Named g c q} {m : Match C.surface g c q rank}
    (b : Blueprint C n m x) : Drawing C g c q rank x where
  deck := b.deck
  coding := b.frame.coding
  connectors := b.connector
  stems := b.walk.stems n m (orientation n m b.walk b.sign)
  panels := b.panels
  flip := b.flip
  tracks := b.sleeve.tracks n m
  circuit := circuitOf c
  fly t ht tc := (b.walk t ht tc).flight ((routeFacts n).2.1 _)
  lengths := b.lengths

#print axioms Blueprint.drawing
end
end Klein.Pants.Weave.Paving

namespace Klein.Pants
open Primitive Weave.Paving
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : X} {model : E → X} {l : ℕ → ℝ}

structure ChartCuts (atlas : Atlas M K model) (x : X) (C : Lifted.Cycles l) : Prop where
  mirror : MirrorLaw atlas
  develop : ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Blueprint C n m (atlas.C.coord p))

theorem ChartCuts.geometric {atlas : Atlas M K model} {x : X} {C : Lifted.Cycles l}
    (h : ChartCuts atlas x C) : GeometricCuts atlas x C := by
  refine ⟨h.mirror,?_⟩
  intro g c q n rank m
  obtain ⟨p,hp,⟨b⟩⟩ := h.develop g c q n rank m
  exact ⟨p,hp,⟨b.drawing⟩⟩

#print axioms ChartCuts.geometric
end
end Klein.Pants
