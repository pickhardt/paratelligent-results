import ANeighborhood
import AStraight

/-! # All required boundary walks from the three canonical polygons -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Boundaries
variable {C : Catalog a} {d : Sheets a} {m : Marks a i j k} (B : Boundaries C d m)

theorem both (h : ∀ b, B.read (m.tri b) ≠ none) : ∀ b, B.small b ≠ none := by
  intro b
  simpa only [B.short (b:=b) (List.Perm.refl _)] using h b

theorem six_perm {w : List Arc} (p : w.Perm canonical) : w.Perm m.six.reverse :=
  p.trans ((List.reverse_perm _).trans m.hex_perm).symm

def ribbon (D : Development d) : Ribbon C d.periods m where
  idx := B.read
  short w n e := by
    have u := Classical.choose_spec (m.canonical_tri n e)
    rw [B.short u]
    exact (B.triangle _).copy (by decide) u
  liftDisk _ w n e l := by
    obtain ⟨b,u⟩ := m.canonical_tri n e
    rw [B.short u] at l
    exact D.straight m b ((B.triangle b).disk l).1
  long w n _ p h := by
    rw [B.long n]
    exact (B.hexagon (B.both h)).copy (by decide) (six_perm p)
  iso w n _ p h l := by
    rw [B.long n] at l
    exact (B.hexagon (B.both h)).cap l (six_perm p)
  hull := by rw [B.labels];exact B.region.hull rfl

#print axioms ribbon
end Boundaries
end
end Klein.Primitive.Lifted.Darts
