import MGCuts
/-! All seven circuits occur among the actual labelled curves.
The index depends only on the layout and the curve label. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

def circuitOf (c : Mark.L) (t : ℕ) : Fin 7 :=
  ⟨which (idOf c t) % 7, Nat.mod_lt _ (by decide)⟩

def RouteFacts (g c : Mark.L) : Prop :=
  (∀ j : Fin 7, ∃ t ∈ g, t ∉ c ∧ circuitOf c t = j) ∧
  (∀ j : Fin 7, slots c j.val ≠ []) ∧
  (∀ t ∈ g, t ∉ c → ∀ p ∈ c, (flow c (circuitOf c t) p).natAbs = if cross t p then 1 else 0)

instance (g c : Mark.L) : Decidable (RouteFacts g c) := by unfold RouteFacts; infer_instance

set_option maxHeartbeats 37000000 in
theorem routeFacts (n : Primitive.Named g c q) : RouteFacts g c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

#print axioms routeFacts
end
end Klein.Pants.Weave.Paving
