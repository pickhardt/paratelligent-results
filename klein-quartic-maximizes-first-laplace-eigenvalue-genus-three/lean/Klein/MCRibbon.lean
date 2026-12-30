import MCCaps

/-! # Recognition of the boundary components
The period, rotation and homology are computed from the marked
curves. Only genuine closed walks enter the geometric inputs. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Marks
variable (m : Marks a i j k)

theorem shortWalk {d w} (n : List.length w = 3)
    (e : circuit m.code d w = true) : m.boundary m.faceDir w := by
  have h : d = m.faceDir := (triangle_dir n e).trans (sameHand _ _)
  exact h ▸ m.belongs d w e

theorem longWalk {d w} (n : List.length w = 6) (e : circuit m.code d w.reverse = true)
    (p : w.Perm canonical) :
    d = !m.faceDir ∧ m.boundary (!m.faceDir) w.reverse := by
  have z := hexagon_dir (by simpa using n : w.reverse.length = 6) e
    ((List.reverse_perm w).trans p)
  have h : d = !m.faceDir := z.trans (congrArg (!·) (sameHand _ _))
  exact ⟨h,h ▸ m.belongs d w.reverse e⟩

def tri (b : Bool) := A m.code m.faceDir b
def six := H m.code m.faceDir
def labels (idx : List Arc → Option ℕ) :=
  [idx (m.tri false),idx (m.tri true),idx m.six]

end Marks

structure Ribbon (C : Catalog a)
    (p : PrimitiveClass a) (m : Marks a i j k) where
  idx : List Arc → Option ℕ
  short : ∀ w : List Arc, w.length = 3 → m.boundary m.faceDir w →
    Edge a 3 (w.map m.width).sum (m.rotations m.faceDir w) (w.map (p.edge m)).sum (idx w)
  liftDisk : m.collapse = false → ∀ w : List Arc, w.length = 3 → m.boundary m.faceDir w →
    idx w = none → Nonempty (Straight a i j k)
  long : ∀ w : List Arc, w.length = 6 → m.boundary (!m.faceDir) w.reverse →
    w.Perm canonical → (∀ x, idx (m.tri x) ≠ none) →
    Edge a 6 (w.map m.width).sum (m.rotations (!m.faceDir) w) (w.map (p.edge m)).sum (idx w)
  iso : ∀ w : List Arc, w.length = 6 → m.boundary (!m.faceDir) w.reverse →
    w.Perm canonical → (∀ x, idx (m.tri x) ≠ none) → idx w = none →
    Nonempty (Cap (w.map m.width).sum (m.rotations (!m.faceDir) w))
  hull : Hull C i j k (m.labels idx)

namespace Ribbon
variable {m : Marks a i j k} {p : PrimitiveClass a} {C : Catalog a} (R : Ribbon C p m)

theorem both {d : Bool} (he : d = !m.faceDir)
    (h : ∀ x, R.idx ((p.pattern m).T (!d) x) ≠ none) : ∀ x, R.idx (m.tri x) ≠ none := by
  rw [he,Bool.not_not] at h
  exact h

def faces : Faces m where
  p := p.pattern m
  idx := R.idx
  clockwise d w n e := by
    rw [p.turn_short]
    exact R.short w n (m.shortWalk n e)
  develop d w n e h := by
    cases t : m.collapse with
    | true => exact ⟨m.through t⟩
    | false => exact R.liftDisk t w n (m.shortWalk n e) h
  reverse d w n e u h := by
    obtain ⟨f,g⟩ := m.longWalk n e u
    rw [p.turn_long]
    exact R.long w n g u (R.both f h)
  regular d w n e u h := by
    obtain ⟨f,g⟩ := m.longWalk n e u
    rw [p.turn_long]
    exact R.iso w n g u (R.both f h)

def thickening {torus : ℕ → ℕ → ℕ → Prop} (eq : C.supports = torus) : Thickening m torus where
  faces := R.faces
  fill d h e f := by
    have g := m.direction d false h.1
    subst d
    change R.idx (m.tri false) = none at e
    change R.idx (m.tri true) = none at f
    exact ⟨R.hull.patch eq (R.idx m.six) (by rw [Marks.labels,e,f])⟩
  remaining d h e u v l r := by
    have g := m.direction d false h.1
    subst d
    change R.idx m.six = none at e
    change R.idx (m.tri false) = some u at l
    change R.idx (m.tri true) = some v at r
    exact ⟨R.hull.outside u v (by rw [Marks.labels,e,l,r])⟩

#print axioms faces
#print axioms thickening
end Ribbon

end Darts
end
end Klein.Primitive.Lifted
