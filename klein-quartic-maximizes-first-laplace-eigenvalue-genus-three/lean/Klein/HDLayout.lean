import MarkRigidity
import TreeIndices
/-! # The three disjoint-cuff layouts and the seven cycles

Label the edges of the four-vertex pants graph in the same order as
the metric circuits. A test below checks the support at every turn,
including all four turns of the quadrilaterals. -/
namespace Klein.Pants
open Mark Pf Box.Tetra
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 33000

def Named (g c q : L) :=
  (g = C0.g ∧ c = c0 ∧ q = q0) ∨ (g = C1.g ∧ c = c1 ∧ q = q1) ∨
  (g = C2.g ∧ c = c2 ∧ q = q2)

def name (c : L) (i : ℕ) :=
  (if c = c0 then [12,35,47,55,59,20] else [14,17,31,47,33,62]).getD (i%6) 0

def Fits (c : L) (t i : ℕ) : Prop :=
  ∀ j : Fin 4, j.val < count i → name c (Box.Tetra.edge i j.val) ∈ support c t

instance (c : L) (t i : ℕ) : Decidable (Fits c t i) := by unfold Fits; infer_instance

def Layout (g c q : L) : Prop :=
  (∀ k : Fin 12, k.val < 6 → name c k.val ∈ g) ∧
  (∀ t ∈ q, t ∈ g) ∧
  (∀ i : Fin 15, 12 ≤ i.val → ∃ t ∈ q, Fits c t i.val) ∧
  (∀ t ∈ remaining g c q, ∃ a : Fin 4, Fits c t (3*a.val)) ∧
  (remaining g c q).Nodup ∧ (remaining g c q).length = 10

instance (g c q : L) : Decidable (Layout g c q) := by unfold Layout; infer_instance

variable {g c q : L}
theorem Named.layout (h : Named g c q) : Layout g c q := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem Fits.hit {t i : ℕ} (h : Fits c t i) (j : ℕ) (hj : j < count i) :
    name c (Box.Tetra.edge i j) ∈ support c t :=
  h ⟨j,by unfold count at hj; split at hj <;> omega⟩ hj

#print axioms Named.layout
end Klein.Pants
