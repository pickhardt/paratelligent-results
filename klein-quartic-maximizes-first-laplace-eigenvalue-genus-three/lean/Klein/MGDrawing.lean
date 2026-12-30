import MGFlight
import MGSurvey
import LGMarked
/-! # Marking from the local cut geometry -/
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

open Primitive.Lifted
variable {C : Cycles l} {D : Weave.Deck C.surface}

structure Drawing (C : Cycles l) (g c q : Mark.L) (rank : ℕ → ℕ) (x : Point) where
  deck : Weave.Deck C.surface
  coding : Coding deck
  connectors : Connector deck c rank
  stems : connectors.Stems
  panels : ∀ j : Fin 7, Panels connectors x (Strip.index j)
  flip : Flip connectors
  tracks : Tracks C.surface c q rank
  circuit : ℕ → Fin 7
  fly : ∀ t ∈ g, t ∉ c → Flight connectors tracks coding (circuit t) t
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

def Drawing.marked (v : Drawing C g c q rank x) (named : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) : Weave.Marked C.surface g c q rank x where
  deck := v.deck
  tours := v.stems.tours named
  reflection := v.flip.reflection v.stems named
  assembly := Panels.seven v.stems named v.panels (pinch named m v.lengths sys short)
  lanes := v.tracks.lanes named m
  triangle := v.tracks.turns
  circuit := v.circuit
  itinerary t ht tc := by
    rw [v.tracks.travel_eq named m, v.stems.expanded named _ (v.circuit t).isLt,v.tracks.turns_eq]
    exact (v.fly t ht tc).reading sys (short _ (m.early t ht))
  lengths := v.lengths

#print axioms Drawing.marked
end Paving
end
end Klein.Pants.Weave
