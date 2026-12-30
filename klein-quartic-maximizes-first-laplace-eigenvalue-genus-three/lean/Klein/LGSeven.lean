import LGPeriod

/-! # Seven base developments, including the omitted circuits

The first twelve word numbers use three translations of each
triangle. Changing the translation does not change the list of
seams or the base tour of the circuit. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip Box.Spin
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}
namespace Development

abbrev Seven (f : Tours d c rank) (x : Point) :=
  (j : Fin 7) → Assembly f x (Strip.index j)

def move {f : Tours d c rank} {i j : ℕ} (v : Assembly f x i)
    (h : which j = which i) (k : count j = count i) : Assembly f x j := by
  have e : Box.Tetra.edge j = Box.Tetra.edge i := by
    funext u
    simp only [Box.Tetra.edge,h,k]
  have b : before x j v.seam = before x i v.seam := by
    funext u
    simp only [before,chain,halfTurn,e,h]
  have g' : gen f j = gen f i := by
    funext u
    simp only [gen,here,e,h]
  have t : stretch x j = stretch x i := by
    funext u
    simp only [stretch,e]
  exact ⟨v.D,v.seam,by rw [k]; exact v.pos,by simp only [k,e];exact v.pants,
    by rw [h,k,b]; exact v.initial,by rw [b,k,g',t];exact v.crossings⟩

def complete {f : Tours d c rank} (p : Seven f x) (i : ℕ) (hi : i < 15) :
    Assembly f x i := by
  have h : ∀ u : Fin 15, which u = which (Strip.index (which u)) ∧
      count u = count (Strip.index (which u)) := by decide
  exact move (p ⟨which i,some_edge i hi⟩) (h ⟨i,hi⟩).1 (h ⟨i,hi⟩).2

#print axioms complete
end Development
end
end Klein.Pants.Weave

