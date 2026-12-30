import BCatalog
import BSeparate

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! The only contour occurrences used are the explicitly drawn rims.
The two generic topological laws address disks and parallel circles. -/
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D} {i j : ℕ} {r s : ℝ}

open Triple
variable [TopologicalSpace C.Point] [LocallyConnectedSpace C.Point]
    {q : Triple C} {J : Frames a}

structure Embedding (J : Frames a) (d : Drawing a q) where
  wall : ∀ b, Wall J ((cuffs a q).get b) (rims d.seams.chart b)
  circular : ∀ b, d.mesh.chi (rims d.seams.chart b) = 0
  disk : ∀ U, IsOpen U → IsConnected U → d.mesh.chi U = 1 →
    ∀ b, frontier U ≠ rims d.seams.chart b
  parallel : ∀ b c, b ≠ c → (cuffs a q).get b = (cuffs a q).get c →
    ∃ W, IsOpen W ∧ IsConnected W ∧ frontier W = rims d.seams.chart b ∪
      rims d.seams.chart c ∧ d.mesh.chi (closure W) = 0
  orientable : ∀ u : Exterior d.seams.region, ∃ g : ℕ,
    d.mesh.chi u.region = 2 - 2 * (g : ℤ) - (d.seams.pieces.rims u).length

namespace Embedding
variable {d : Drawing a q} (e : Embedding J d)

def occurrence (d : Drawing a q) (P : Set C.Point) (i : ℕ) : Prop :=
  ∃ b, P = rims d.seams.chart b ∧ i = (cuffs a q).get b

def law : Contour C d.mesh where
  represents := occurrence d
  circle _ _ h := by obtain ⟨b,rfl,_⟩ := h;exact e.circular b
  essential U o h _ k t := by
    obtain ⟨b,p,_⟩ := k
    exact e.disk U o h t b p
  annulus P Q i p q dis := by
    obtain ⟨b,rfl,l⟩ := p
    obtain ⟨c,rfl,r⟩ := q
    have n : b ≠ c := by
      rintro rfl
      exact disjoint_left.mp dis (mem_range_self (0:ℝ)) (mem_range_self (0:ℝ))
    exact e.parallel b c n (l.symm.trans r)
  crossing P Q i j p q ne h := by
    obtain ⟨b,rfl,rfl⟩ := p
    obtain ⟨c,rfl,rfl⟩ := q
    exact (e.wall b).meet (e.wall c) ne h

def outerGenus (d : Drawing a q) (u : Exterior d.seams.region) :=
  ((2 - d.mesh.chi u.region - (d.seams.pieces.rims u).length : ℤ)/2).toNat

include e in
theorem exterior (u : Exterior d.seams.region) : d.mesh.chi u.region =
    2 - 2 * (outerGenus d u : ℤ) - (d.seams.pieces.rims u).length := by
  obtain ⟨g,h⟩ := e.orientable u
  unfold outerGenus
  omega

variable (u : ∀ q : Triple C, Drawing a q) (s : ∀ q, Embedding J (u q))

def cutting (q : Triple C) : Cutting (domains u) q (cuffs a q) where
  mesh := (u q).mesh
  law := (s q).law
  collars := (u q).seams.pieces
  numbering := Equiv.refl _
  labels b := ⟨b,rfl,rfl⟩
  ambient := (u q).ambient
  center := by
    change (u q).mesh.chi (u q).seams.region =
      2 - 2 * ((u q).genus : ℤ) - (cuffs a q).length
    rw [(u q).central,(u q).handle]
    omega
  genus := outerGenus (u q)
  localEuler := (s q).exterior

def cell (q : Triple C) : Cellular (domains u) q.m (labels a q) where
  S := q
  data := cutting u s q
  point := by
    change q.point ∈ interior (u q).seams.region
    rw [(u q).seams.inner_eq]
    exact (u q).seams.contains
  clear := (u q).clear
  extra := (u q).extra
  subdivision := (u q).subdivision

#print axioms cell
end Embedding
end
end Klein.CellComparison
