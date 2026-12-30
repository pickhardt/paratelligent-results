import ADrawStems

/-! Three oriented pants boundary equations and a single transverse
sign on a circuit fix all of its signed incidences. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

namespace Routing
def matrix (j k : ℕ) := (flows.getD j []).getD k 0

def witness (j : ℕ) := [0,0,1,3,0,0,1].getD j 0

def Columns (c : Mark.L) : Prop :=
  (∀ p ∈ c, ∃ k : Fin 6, p = name c k) ∧
  (∀ j : Fin 7, ∀ k : Fin 6, name c k ∈ c ∧ flow c j (name c k) = matrix j k) ∧
  (∀ j : Fin 7, name c (witness j) ∈ c ∧ flow c j (name c (witness j)) = 1)

instance (c : Mark.L) : Decidable (Columns c) := by unfold Columns;infer_instance

theorem columns (n : Primitive.Named g c q) : Columns c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem unique (j : Fin 7) (r : ℕ → ℤ)
    (h0 : r 0 + r 1 + r 2 = 0) (h1 : r 3 + r 4 = r 0) (h2 : r 5 = r 1 + r 3)
    (off : ∀ k : Fin 6, matrix j k = 0 → r k = 0)
    (one : r (witness j) = 1) :
    r 0 = matrix j 0 ∧ r 1 = matrix j 1 ∧ r 2 = matrix j 2 ∧
      r 3 = matrix j 3 ∧ r 4 = matrix j 4 ∧ r 5 = matrix j 5 := by
  have a : matrix j 0 = 0 → r 0 = 0 := off ⟨0,by decide⟩
  have b : matrix j 1 = 0 → r 1 = 0 := off ⟨1,by decide⟩
  have d : matrix j 2 = 0 → r 2 = 0 := off ⟨2,by decide⟩
  have e : matrix j 3 = 0 → r 3 = 0 := off ⟨3,by decide⟩
  have f : matrix j 4 = 0 → r 4 = 0 := off ⟨4,by decide⟩
  have i : matrix j 5 = 0 → r 5 = 0 := off ⟨5,by decide⟩
  clear off
  fin_cases j <;> norm_num [matrix,flows,witness,List.getD] at a b d e f i one ⊢ <;> omega

def Balanced (B : Connector D c rank) : Prop :=
  let v := B.side ∘ name c
  v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 = v 0 ∧ v 5 = v 1 + v 3

theorem determine (h : Balanced B) (n : Primitive.Named g c q) (j : Fin 7)
    (y : Coordinates)
    (off : ∀ p ∈ c, flow c j p = 0 → form y (B.side p) = 0)
    (one : form y (B.side (name c (witness j))) = 1) :
    ∀ p ∈ c, form y (B.side p) = flow c j p := by
  let r := fun k => form y (B.side (name c k))
  obtain ⟨a,b,d⟩ := h
  have h0 : r 0 + r 1 + r 2 = 0 := by
    simpa only [Function.comp_apply,map_add,map_zero] using congrArg (form y) a
  have h1 : r 3 + r 4 = r 0 := by
    simpa only [Function.comp_apply,map_add] using congrArg (form y) b
  have h2 : r 5 = r 1 + r 3 := by
    simpa only [Function.comp_apply,map_add] using congrArg (form y) d
  have s := unique j r h0 h1 h2 (fun k e =>
    off _ ((columns n).2.1 j k).1 (((columns n).2.1 j k).2.trans e)) one
  intro p hp
  obtain ⟨k,rfl⟩ := (columns n).1 p hp
  rw [((columns n).2.1 j k).2]
  change r k = matrix j k
  obtain ⟨s0,s1,s2,s3,s4,s5⟩ := s
  fin_cases k
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5

#print axioms determine
end Routing
end
end Klein.Pants.Weave.Paving
