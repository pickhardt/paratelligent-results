import JGIntegral

/-! # Six explicit geometric probes

Use the triangular cycles based at vertex zero and the three
chords opposite this vertex. The prescribed odd lifts put all
three triangular cycles in one Lagrangian subspace. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Star
abbrev Route (c : Mark.L) :=
  {p : ℕ // p ∈ c} ⊕ ((i : Fin 7) × {r : Lift // Legal c i r})

def anchor (c : Mark.L) (k : Fin 6) (p : ℕ) : ℤ :=
  if k=1 then if p=name c 4 then -1 else 1
  else if p=name c 1 then -1 else 1

def BasisCheck (c : Mark.L) :=
  ∀ k : Fin 6, if k.val < 3 then
    (∀ p ∈ c, anchor c k p % 2 = 1) ∧
    (∀ f, Integral.loopV c k.val (anchor c k) f = axis k f)
  else name c k.val ∈ c ∧
    (∀ f, Integral.edgeV c (name c k.val) f = axis k f)

instance : Decidable (BasisCheck c) := by unfold BasisCheck;infer_instance

theorem check (n : Primitive.Named g c q) : BasisCheck c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

def probe (n : Primitive.Named g c q) (k : Fin 6) : Route c := by
  have h := check n k
  by_cases i : k.val < 3
  · rw [if_pos i] at h
    refine .inr ⟨⟨k.val,by omega⟩,anchor c k,?_⟩
    intro p hp
    simp only [if_pos (show k.val<4 by omega)]
    have w := h.1 p hp
    exact ⟨anchor c k p / 2,by omega⟩
  · rw [if_neg i] at h
    exact .inl ⟨_,h.1⟩

def vector (d : Double c) : Route c → Coordinates
 | .inl p => d.cuff p
 | .inr ⟨i,r⟩ => d.loop i r

theorem probes (n : Primitive.Named g c q) (k : Fin 6) :
    vector (Integral.witness n) (probe n k) = axis k := by
  have h := check n k
  by_cases e : k.val < 3
  · rw [if_pos e] at h
    simp only [probe,dif_pos e,vector]
    exact funext h.2
  · rw [if_neg e] at h
    simp only [probe,dif_neg e,vector]
    exact funext h.2
#print axioms probes
end Star

end
end Klein.Pants.Weave

