import HDegree
/-! # The homological coding of the seven circuits

Read the cuff labels as the edges 01,02,03,12,13,23. A positive
entry in the flow matrix traverses a cuff from the lower to the
higher vertex. The twenty-one classes are the cuffs, three zero
quadrilaterals and twelve triangles marked by one positive offset.
The finite identities check this dictionary for all three deletions. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}


def labels (c : Mark.L) :=
  if c = c0 then [12,35,47,55,59,20] else [14,17,31,47,33,62]

def idOf (c : Mark.L) : ℕ → ℕ := if c = c0 then
  fun t => [0,42,62,21,34,54,61,0,49,45,14,33,27,31,28].idxOf t
else fun t => [61,28,34,59,20,42,35,12,45,27,0,21,49,55,54].idxOf t

def flows : List (List ℤ) :=
  [[1,-1,0,1,0,0], [1,0,-1,0,1,0], [0,1,-1,0,0,1], [0,0,0,1,-1,1],
   [1,0,-1,1,0,1], [1,-1,0,0,1,-1], [0,1,-1,-1,1,0]]

def flow (c : Mark.L) (i p : ℕ) : ℤ :=
  ((flows.getD i []).getD ((labels c).idxOf p) 0)

def inc (c : Mark.L) (t p : ℕ) : ℤ :=
  if t ∈ c then 0 else flow c (which (idOf c t)) p

def offset (c : Mark.L) (t p : ℕ) : ℤ :=
  if idOf c t < 12 then
    if p = name c (Box.Tetra.edge (idOf c t) (idOf c t % 3)) then 1 else -1
  else 0

def pairing (c : Mark.L) (t u : ℕ) : ℤ :=
  ((c.map fun p => (offset c t p-offset c u p)*inc c t p*inc c u p)).sum

def Conditions (g c q : Mark.L) : Prop :=
  (∀ t ∈ g, ∀ p ∈ c, (inc c t p).natAbs = if cross t p then 1 else 0) ∧
  (∀ t ∈ g, t ∉ c → ∀ u ∈ g, u ∉ c →
    (pairing c t u).natAbs = if cross t u then 2 else 0) ∧
  (∀ t ∈ g, t ∉ c → idOf c t < 15) ∧
  (∀ t ∈ q, t ∉ c ∧ 12 ≤ idOf c t) ∧
  (∀ t ∈ q, ∀ i : Fin 15, 12 ≤ i.val → Fits c t i.val → idOf c t = i.val) ∧
  (∀ t ∈ remaining g c q, t ∉ c ∧ idOf c t < 12 ∧
    ∀ a : Fin 4, Fits c t (3*a.val) → idOf c t / 3 = a.val ∧
      ∀ j : Fin 3, offset c t (name c (Box.Tetra.edge (3*a.val) j.val)) = key (idOf c t % 3) j.val) ∧
  (∀ i : Fin 15, ∀ j : Fin 4, j.val < count i.val →
    name c (Box.Tetra.edge i.val j.val) ∈ c ∧
    (∀ k : Fin 4, k.val < count i.val →
      name c (Box.Tetra.edge i.val j.val) = name c (Box.Tetra.edge i.val k.val) → j = k)) ∧
  (∀ i : Fin 15, (flow c (which i.val) (name c (Box.Tetra.edge i.val 0))).natAbs = 1) ∧
  (∀ a : Fin 4, ∀ j : Fin 3, ∃ w ∈ q,
      cross w (name c (Box.Tetra.edge (3*a.val) j.val)) = true)

instance (g c q : Mark.L) : Decidable (Conditions g c q) := by
  unfold Conditions
  infer_instance

set_option maxHeartbeats 80000000 in
theorem verify (n : Primitive.Named g c q) : Conditions g c q := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

#print axioms verify
end Weave
end
end Klein.Pants
