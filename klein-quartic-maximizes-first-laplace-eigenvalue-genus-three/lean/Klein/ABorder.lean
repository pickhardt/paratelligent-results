import AHol
import AHalf
import AAngles

/-! # A boundary in the covering group
The two possibilities are a closed polygon in the plane, or a path
from one point to its translate by a conjugate of a primitive motion.
The edge records use only the resulting mod-two class. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

attribute [local instance] Sheets.grp


structure Border (d : Sheets a) (m : Marks a i j k) (side : Bool) (w : List Arc)
    (n : ℕ) [NeZero n] (idx : Option ℕ) where
  disk : idx = none → d.word m w = 1 ∧
    ∃ f : Fan n (m.rotations side w), n = 6 → 0 < f.area ∧ f.area ≤ Fan.regular (w.map m.width).sum
  essential : ∀ b, idx = some b → a.surface.simple b ∧
    (∃ z, d.word m w = z * d.mon b * z⁻¹ ∨ d.word m w = z * (d.mon b)⁻¹ * z⁻¹) ∧
    Nonempty (Strip.Sides m side w n (l b))

namespace Border
variable {d : Sheets a} {m : Marks a i j k} {side : Bool} {w : List Arc} {idx : Option ℕ}
    {n : ℕ} [NeZero n]

def edge (g : Border d m side w n idx) (h : 2 ≤ n) :
    Edge a n (w.map m.width).sum (m.rotations side w) (w.map (d.periods.edge m)).sum idx where
  disk e := by
    obtain ⟨he,f,_⟩ := g.disk e
    refine ⟨f.nonneg h,fun t => ?_⟩
    rw [← d.chain m w t,he,d.trivial]
    rfl
  essential b e := by
    obtain ⟨s,⟨z,hz⟩,⟨p⟩⟩ := g.essential b e
    exact ⟨s,⟨p.chain⟩,d.core m z hz⟩

def copy (g : Border d m side w n idx) (h : 2 ≤ n) {u : List Arc} (v : u.Perm w) :
    Edge a n (u.map m.width).sum (m.rotations side u) (u.map (d.periods.edge m)).sum idx := by
  rw [(v.map m.width).sum_eq,Marks.rotations,(v.map (m.rotation side)).sum_eq,
    (v.map (d.periods.edge m)).sum_eq]
  exact g.edge h

theorem cap (g : Border d m side w 6 idx) (h : idx = none) {u : List Arc} (v : u.Perm w) :
    Nonempty (Cap (u.map m.width).sum (m.rotations side u)) := by
  obtain ⟨_,f,b⟩ := g.disk h
  rw [(v.map m.width).sum_eq,Marks.rotations,(v.map (m.rotation side)).sum_eq]
  exact ⟨f.cap (b rfl).1 (b rfl).2⟩

#print axioms edge
#print axioms cap
end Border
end
end Klein.Primitive.Lifted.Darts
