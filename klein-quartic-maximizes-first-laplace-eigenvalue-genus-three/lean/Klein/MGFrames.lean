import MGWinding

/-! # Perpendicular frames on open pieces

The initial and terminal frames are normalized at the base point.
The step across each annular connector and its following seam is
local. A peripheral loop is diagonal in the incoming frame. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}


open Development Box.Spin
variable (D : Action d) (F : Mark.L → Mat)
  (b : ℕ → Mat) (f : ℕ → d.Γ)

def Propagate (w : Mark.L) :=
  Steps w (fun p r => PS (mul (F (p::r)) (D.R (f p))) (mul (b p) (F r)))

theorem chain_rule (w : Mark.L) (last : F [] = unit) (v : Propagate D F b f w) :
    PS (mul (F w) (D.R (route f w))) (run b w) := by
  induction w with
  | nil =>
    rw [last,mleft]
    exact D.one
  | cons p r ih =>
    change PS _ (mul (b p) (run b r))
    rw [rCons]
    refine ((D.product _ _).left _).trans ?_
    rw [←assoc]
    refine ((Steps.head v).right _).trans ?_
    rw [assoc]
    exact (ih (Steps.tail v)).left _

theorem insert_one {B V : Mat} {u v z : d.Γ} {t : ℝ}
    (frame : PS (mul V (D.R u)) B)
    (shift : PS (mul V (D.R v)) (mul (diagonal t) V))
    (pass : u * z = v * u) :
    PS (mul B (D.R z)) (mul (diagonal t) B) := by
  refine (frame.symm.right _).trans ?_
  rw [assoc]
  refine ((D.product _ _).symm.left _).trans ?_
  rw [pass]
  refine ((D.product _ _).left _).trans ?_
  rw [← assoc]
  refine (shift.right _).trans ?_
  rw [assoc]
  exact frame.left _

theorem insert_all (w : Mark.L) (v z : ℕ → d.Γ) (t : ℕ → ℝ)
    (last : F [] = unit) (dev : Propagate D F b f w)
    (shift : Steps w (fun p r => PS (mul (F (p::r)) (D.R (v p)))
      (mul (diagonal (t p)) (F (p::r)))))
    (pass : Steps w (fun p r => route f (p::r) * z p = v p * route f (p::r))) :
    Development.Insert D b z t w := by
  induction w with
  | nil => trivial
  | cons p r ih =>
    rw [Development.Insert]
    exact ⟨insert_one D (chain_rule _ _ _ _ _ last dev) shift.head pass.head,
      ih (Steps.tail dev) shift.tail pass.tail⟩

#print axioms insert_all
end Paving
end
end Klein.Pants.Weave
