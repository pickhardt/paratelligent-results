import ADrawCuts

/-! # A marked cutting diagram on the fixed reference plane of a competitor -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

open Box Box.Tetra Mark Pf Pf.Homology Strip
variable {g c q : Mark.L} {rank : ℕ → ℕ} {x : Point}

structure Plan (a : Anchored D) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  connector : Connector D c rank
  panels : ∀ j : Fin 7, Panels connector x (Strip.index j)
  flip : Flip connector
  sleeve : Sleeve C c q rank
  walk : Traversals connector (sleeve.tracks n m) a.coding g
  balance : Routing.Balanced connector
  signs : ∀ j : Fin 7, (walk (representative n j) (repFacts n j).1 (repFacts n j).2.1).AtOne
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

def Plan.blueprint {a : Anchored D} {n : Primitive.Named g c q}
    {m : Match C.surface g c q rank} (p : Plan a n m x) : Blueprint C n m x :=
  ⟨D,a,p.connector,p.panels,p.flip,p.sleeve,p.walk,Or.inr ⟨p.balance,p.signs⟩,p.lengths⟩

#print axioms Plan.blueprint
end
end Klein.Pants.Weave.Paving
