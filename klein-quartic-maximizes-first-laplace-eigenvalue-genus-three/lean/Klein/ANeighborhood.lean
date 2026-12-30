import ACarry
import ABorder

/-! # Subdivided neighborhoods of the six arcs
The three resolutions are read from the two triangular labels and the
hexagonal label. Subdivision vertices cancel against the extra edges. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def labels3 (small : Bool → Option ℕ) (large : Option ℕ) := [small false,small true,large]

structure Neighborhood (C : Catalog a) (m : Marks a i j k) (v : List (Option ℕ)) where
  S : C.Surface
  inside : containsArcs m C S
  parts : CutAlong C S (uncapped v)
  extra : Arc → ℕ
  euler : 2 * C.genus S + C.holes S + caps v + 3 + (∑ x, extra x) =
    2 + ∑ x, (1 + extra x)

def Neighborhood.hull {C : Catalog a} {m : Marks a i j k} {v : List (Option ℕ)}
    (r : Neighborhood C m v) (len : v.length = 3) : Hull C i j k v where
  S := r.S
  cut := r.parts
  number := len
  carries := all_carriers m C r.S r.inside
  euler := by
    have e := r.euler
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at e
    rw [Fintype.card_fin]
    omega

structure Boundaries (C : Catalog a) (d : Sheets a) (m : Marks a i j k) where
  small : Bool → Option ℕ
  large : Option ℕ
  triangle : ∀ b, Border d m m.faceDir (m.tri b) 3 (small b)
  hexagon : (∀ b, small b ≠ none) →
    Border d m (!m.faceDir) m.six.reverse 6 large
  region : Neighborhood C m (labels3 small large)

namespace Boundaries
variable {C : Catalog a} {d : Sheets a} {m : Marks a i j k} (B : Boundaries C d m)

open Classical in
def read (w : List Arc) :=
  if w.length = 3 then B.small (if w.Perm (m.tri false) then false else true) else B.large

theorem short {w : List Arc} {b : Bool} (u : w.Perm (m.tri b)) : B.read w = B.small b := by
  have e : w.length = 3 := u.length_eq
  rw [read,if_pos e]
  cases b
  · rw [if_pos u]
  · rw [if_neg (fun h => m.separate (u.symm.trans h))]

theorem long {w : List Arc} (n : w.length = 6) : B.read w = B.large := by
  simp [read,n]

theorem labels : m.labels B.read = labels3 B.small B.large := by
  rw [Marks.labels,B.short (List.Perm.refl _),B.short (List.Perm.refl _),B.long (w:=m.six)
    m.hex_perm.length_eq]
  rfl

#print axioms Neighborhood.hull
end Boundaries
end
end Klein.Primitive.Lifted.Darts
