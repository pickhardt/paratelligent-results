import JGCode
/-! # Reading edge lifts from an ordered word

The same tetrahedral edge occurs at most once on a short route.
Extend the lift coordinates arbitrarily with legal parity away from
that support. Only the traversed entries will be used in holonomy. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

abbrev Shifts := ℕ → ℤ

private def pos (c : Mark.L) (i p : ℕ) : ℕ :=
  if h : ∃ j < count i, name c (Box.Tetra.edge i j) = p then Classical.choose h else count i

def decode (c : Mark.L) (i : ℕ) (r : Shifts) (p : ℕ) : ℤ :=
  if pos c i p < count i then r (pos c i p) else if i < 12 then 1 else 0

def here (c : Mark.L) (i j : ℕ) := name c (Box.Tetra.edge i j)

variable (n : Primitive.Named g c q) {i : ℕ} {r : Shifts}

include n in
theorem visited (hi : i < 15) {j : ℕ} (hj : j < count i) :
    here c i j ∈ c ∧ decode c i r (here c i j) = r j := by
  have e : ∃ k < count i, name c (Box.Tetra.edge i k) = here c i j := ⟨j,hj,rfl⟩
  obtain ⟨u,v⟩ := Classical.choose_spec e
  have b : count i ≤ 4 := by unfold count;split <;> decide
  obtain ⟨mem,unique⟩ := (verify n).2.2.2.2.2.2.1 ⟨i,hi⟩ ⟨j,by omega⟩ hj
  have z : j = Classical.choose e := congrArg Fin.val
    (unique ⟨Classical.choose e,by omega⟩ u v.symm)
  have arg : pos c i (here c i j) = j := by unfold pos;rw [dif_pos e];exact z.symm
  exact ⟨mem,by rw [decode,arg,if_pos hj]⟩

include n in
theorem canonical {a : Fin 4} :
    ∀ t ∈ remaining g c q, Fits c t (3*a.val) → ∀ j < 3,
      offset c t (here c (3*a.val) j) = key (idOf c t % 3) j := by
  intro t ht hit j hj
  exact (((verify n).2.2.2.2.2.1 t ht).2.2 a hit).2 ⟨j,hj⟩

include n in
theorem feet (a : Fin 4) (k : Fin 3) : Feet c q a (key k.val) := by
  intro j hj
  have named : Pants.Named g c q := n
  obtain ⟨w,hw,h⟩ := (verify n).2.2.2.2.2.2.2.2 a ⟨j,hj⟩
  refine ⟨w,hw,h,?_⟩
  have t : difference c w a j = 1 ∨ difference c w a j = -1 := named.feet a ⟨j,hj⟩ w hw h
  rcases t with r|r <;> rw [r] <;> unfold key <;> split
  · exact ⟨0,by decide⟩
  · exact ⟨-1,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩

#print axioms visited
end Weave
end
end Klein.Pants
