import CMPlane
import FourteenDegreeCoordinates
import TreeIndices
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Eight hexagons. The four cyclic orders give opposite orders at
the ends of every edge of the tetrahedron. A local cuff is traversed
from corner 2j to corner 2j+1 on the positive sheet. -/
namespace Klein.Hexagonal
open Real Box.Tetra UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

abbrev Marking := ↥CuffDomain
abbrev Port := Fin 4 × Fin 3
abbrev Width := Fin 6 → ℝ

def origin : Fin 6 → Port := ![(0,0),(0,1),(0,2),(1,2),(1,1),(2,2)]
def target : Fin 6 → Port := ![(1,0),(2,0),(3,0),(2,1),(3,2),(3,1)]
def edgeAt : Fin 4 → Fin 3 → Fin 6 :=
  ![![0,1,2],![0,4,3],![1,3,5],![2,5,4]]

theorem ports : ∀ i, edgeAt (origin i).1 (origin i).2 = i ∧
    edgeAt (target i).1 (target i).2 = i := by decide

theorem full : ∀ v w : Fin 4, v < w → ∃ i, (origin i).1 = v ∧ (target i).1 = w := by
  decide

theorem uses : ∀ p : Port, ∃! i, p = origin i ∨ p = target i := by
  simp only [ExistsUnique]
  decide

def width (p : Marking) (i : Fin 6) := p.val (cuff i.val)
def shift (p : Marking) (i : Fin 6) := p.val (twist i.val)
theorem width_pos (p : Marking) (i : Fin 6) : 0 < width p i :=
  p.property _ (Nat.mod_lt _ (by decide))

def crossing (a b c : ℝ) := invCosh ((cosh a * cosh b + cosh c) / (sinh a * sinh b))

/-- The first perpendicular is the x-axis. At each end travel north
by a cuff half-length, then along the next perpendicular. -/
def tile (a b c : ℝ) : Corners :=
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  ![north a base, base, east d base, east d (north b base),
    east d (north b (east (-f) base)), north a (east e base)]

def corners (w : Width) (v : Fin 4) : Corners :=
  tile (w (edgeAt v 0)) (w (edgeAt v 1)) (w (edgeAt v 2))

def onEdge (i j : Fin 6) (t : ℝ) : Hull :=
  let a := max 0 (min 1 t)
  have lo : 0 ≤ a := le_max_left _ _
  have hi : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  ⟨(1-a) • (Pi.single i (1:ℝ) : Fin 6 → ℝ) + a • (Pi.single j (1:ℝ) : Fin 6 → ℝ),
    convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
      (sub_nonneg.mpr hi) lo (sub_add_cancel _ _)⟩

def seamPoint (j : Fin 3) (t : ℝ) :=
  onEdge (2 * (j.val : Fin 6) + 1) (2 * (j.val : Fin 6) + 2) t

/-- In homogeneous coordinates a point at arclength s along a side
of length a has endpoint weights proportional to sinh(a-s) and sinh s. -/
def rim (j : Fin 3) (a s : ℝ) :=
  onEdge (2 * (j.val : Fin 6)) (2 * (j.val : Fin 6) + 1)
    (sinh s / (sinh (a-s) + sinh s))

def signed (b : Bool) (s : ℝ) := if b then s else -s
theorem signed_flip (b : Bool) (s : ℝ) : signed (!b) s = -signed b s := by
  cases b <;> simp [signed]

#print axioms uses
end
end Klein.Hexagonal
