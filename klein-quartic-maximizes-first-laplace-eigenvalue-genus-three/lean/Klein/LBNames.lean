import ColumnTransport
import Mathlib.Tactic.FinCases

/-! # Label the triangles by normalized projective representatives

If the first matrix entry is one, the last entry has six choices
after excluding the singular matrix. Otherwise the first row is
(0,1) and the second row starts with a nonzero entry. -/
namespace Klein.Stability.Tiles.Atlas
open Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

abbrev Face := Fin 336
abbrev Wall := Fin 3

def rep (i : ℕ) : Column.G :=
  if i < 294 then
    let b := i/42
    let c := (i/6)%7
    let d := i%6
    ⟨1,b,c,if d < b*c%7 then d else d+1⟩
  else ⟨0,1,(i-294)/7+1,(i-294)%7⟩

def index (g : Column.G) : ℕ :=
  if g.a = 1 then g.b*42 + g.c*6 + (if g.d < g.b*g.c%7 then g.d else g.d-1)
  else 294+(g.c-1)*7+g.d

set_option maxHeartbeats 95000000 in
theorem enumerate : (List.range 336).map rep = Column.group := by decide +kernel

set_option maxHeartbeats 95000000 in
theorem encode (i : Face) : index (rep i) = i.val := by
  have h : ∀ j : Face, index (rep j) = j.val := by decide +kernel
  exact h i

theorem member (i : Face) : rep i ∈ Column.group := by
  rw [← enumerate]
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem decode (g : Column.G) (h : g ∈ Column.group) : index g < 336 ∧ rep (index g) = g := by
  rw [← enumerate] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  rw [show index (rep i) = i from encode ⟨i,hi'⟩]
  exact ⟨hi',rfl⟩

theorem wall : ∀ i : Wall, side i ∈ Column.group := by decide +kernel
#print axioms decode

end
end Klein.Stability.Tiles.Atlas

