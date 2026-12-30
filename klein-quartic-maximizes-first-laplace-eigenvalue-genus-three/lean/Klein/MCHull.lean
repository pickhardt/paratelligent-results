import MCApex

/-! # Accounting for the whole complement of the capped neighborhood

Record all essential boundary labels with multiplicity.  Each region
of the complement has a genus and its list of cuffs.  Subtracting
the Euler characteristics rules out three caps, and rules out
parallel cuffs when two remain. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

structure Catalog (a : Cycles l) where
  Surface : Type
  inside : Surface → Set a.Point
  genus : Surface → ℕ
  holes : Surface → ℕ

namespace Catalog
variable (C : Catalog a)
def carries (S : C.Surface) (x : ℕ) := ∀ t, a.path x t ∈ C.inside S
def supports (u v w : ℕ) := ∃ S : C.Surface,
  C.genus S = 1 ∧ C.holes S = 1 ∧ C.carries S u ∧ C.carries S v ∧ C.carries S w
end Catalog

structure SideRegion where
  genus : ℕ
  cuffs : List ℕ
  incident : cuffs ≠ []

def SideRegion.cost (r : SideRegion) : ℕ := 2*r.genus + r.cuffs.length - 2

def uncapped (v : List (Option ℕ)) := v.filterMap id
def caps (v : List (Option ℕ)) := v.count none

theorem census (v : List (Option ℕ)) : (uncapped v).length + caps v = v.length := by
  induction v with
  | nil => rfl
  | cons x t h =>
    unfold uncapped caps at *
    cases x <;> simp [List.count_cons] <;> omega

/-- Euler additivity, annulus and simultaneous straightening on an
embedded subsurface recorded by its essential boundary labels. -/
structure CutAlong (C : Catalog a) (S : C.Surface) (v : List ℕ) where
  boundary : C.holes S = v.length
  cells : List SideRegion
  flags : ((cells.map SideRegion.cuffs).flatten).Perm v
  add : (2*C.genus S + C.holes S) + (cells.map SideRegion.cost).sum = 6
  parallel : ∀ u, C.genus S ≠ 0 → v = [u,u] →
    ∃ r, cells = [r] ∧ r.genus = 0
  minimal : ∀ u ∈ v, ∀ w ∈ v, u ≠ w → a.surface.meet u w = 0

/-- The resolved graph retracts to a graph with one edge for each
arc and one vertex for each pair of carriers. Attach one disk per
contractible boundary. -/
structure Hull (C : Catalog a) (i j k : ℕ) (v : List (Option ℕ)) where
  S : C.Surface
  cut : CutAlong C S (uncapped v)
  number : v.length = 3
  euler : 2*C.genus S + C.holes S + caps v + Fintype.card (Fin 3) =
    2 + Fintype.card Arc
  carries : ∀ b ∈ [i,j,k], C.carries S b

namespace Hull
variable {C : Catalog a} {v : List (Option ℕ)} (g : Hull C i j k v)

theorem holes : C.holes g.S + caps v = 3 := by
  rw [g.cut.boundary,census,g.number]

theorem identity : 2*C.genus g.S + C.holes g.S + caps v + 3 = 2+6 := by
  simpa [Arc] using g.euler

theorem genus : C.genus g.S = 1 := by
  have x := g.holes
  have y := g.identity
  omega

theorem open_side : 0 < C.holes g.S := by
  by_contra! h
  have b := g.cut.flags.length_eq
  rw [← g.cut.boundary] at b
  have q : g.cut.cells = [] := by
    cases e : g.cut.cells with
    | nil => rfl
    | cons r rs =>
      rw [e,List.map_cons,List.flatten_cons,List.length_append] at b
      have z := List.length_pos_of_ne_nil r.incident
      omega
  have f := g.cut.add
  rw [q,List.map_nil,List.sum_nil,g.genus] at f
  omega

#print axioms open_side
end Hull

end Darts
end
end Klein.Primitive.Lifted
