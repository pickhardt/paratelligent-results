import JGPair

/-! # The circuit is determined by its six crossing counts

A primitive which meets each cuff at most once gives one of the
seven simple circuits after cutting. Its half-turn coordinates have
fixed parity. The reference choice of triangle key does not enter
the input. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}


def Identifiable (g c : Mark.L) := ∀ t ∈ g, t ∉ c → ∀ i : Fin 7,
  (∀ p ∈ c, (flow c i.val p).natAbs = if cross t p then 1 else 0) →
    i.val = which (idOf c t)

instance (g c : Mark.L) : Decidable (Identifiable g c) := by
  unfold Identifiable; infer_instance

theorem unique (n : Primitive.Named g c q) : Identifiable g c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

def delta (c : Mark.L) (r : ℕ → Lift) : Matrix := fun t p => (r t p - offset c t p) / 2

theorem normalize {r : ℕ → Lift} (t : ℕ) (ok : Legal c (which (idOf c t)) (r t)) :
    slide (offset c t) (delta c r t) c = fun p => if p ∈ c then r t p else offset c t p := by
  funext p
  by_cases hp : p ∈ c
  · simp only [slide,if_pos hp,delta]
    have a := ok p hp
    have b := valid (c:=c) t p hp
    by_cases e : which (idOf c t) < 4
    · rw [if_pos e] at a b
      obtain ⟨u,hu⟩ := a
      obtain ⟨v,hv⟩ := b
      omega
    · rw [if_neg e] at a b
      obtain ⟨u,hu⟩ := a
      obtain ⟨v,hv⟩ := b
      omega
  · simp [slide,hp]
#print axioms unique
end Weave
end
end Klein.Pants
