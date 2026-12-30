import MCut

/-! # Locating the succeeding cuff

A directed circuit passes through each of its pants exactly once.
Thus the pant reached across a cuff identifies its successor. The only
return across the end of the list is the step to the initial cuff. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9400000
set_option maxRecDepth 38000
variable {g c q : Mark.L}

private def Successors (c : Mark.L) : Prop :=
  ∀ j : Fin 7, let w := slots c j
               ∀ k ∈ w,
                 (∀ r ∈ w, (Rim.sink c j k).1 = (Rim.source c j r).1 ↔ r = next w k) ∧
                 (prev w k ≠ k ∧ next w (prev w k) = k) ∧
                 ((back w (prev w k)).tail = [] ↔ k = w.headD 0)

private instance (c : Mark.L) : Decidable (Successors c) := by
  unfold Successors
  infer_instance

private theorem successors (n : Primitive.Named g c q) : Successors c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem by_pant (n : Primitive.Named g c q) (j : Fin 7) {p r : ℕ}
    (hp : p ∈ slots c j) (hr : r ∈ slots c j) :
    (Rim.sink c j p).1 = (Rim.source c j r).1 ↔ r = next (slots c j) p :=
  (successors n j p hp).1 r hr

theorem prev_other (n : Primitive.Named g c q) (j : Fin 7) {k : ℕ}
    (hk : k ∈ slots c j) :
    prev (slots c j) k ≠ k ∧ next (slots c j) (prev (slots c j) k) = k :=
  (successors n j k hk).2.1

theorem wrap_iff (n : Primitive.Named g c q) (j : Fin 7) {k : ℕ}
    (hk : k ∈ slots c j) :
    (back (slots c j) (prev (slots c j) k)).tail = [] ↔ k = (slots c j).headD 0 :=
  (successors n j k hk).2.2

#print axioms by_pant
#print axioms prev_other
#print axioms wrap_iff
end
end Klein.Pants.Weave.Paving.Joint
