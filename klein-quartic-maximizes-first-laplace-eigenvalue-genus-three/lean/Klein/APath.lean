import APathReach
import APathLift
import APathNormal

/-! # Recover the cut network from lifted patches

For an open walk the error in the crossing counts is exactly the
difference of the two endpoint levels. Addition of the single-edge
classes therefore recovers a class for every closed walk. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Set Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27000
open Passage
variable {l : ℕ → ℝ} {a : Cycles l} {c : L} {q : Complement a.v id c}

variable {D : CutPlane a} {P : Patches D q}

namespace Potentials
variable (p : Potentials P)

theorem walk {s t : ℕ} {w : List Flag} (h : Walk c (banks q) s t w) :
    ∃ z, ∀ j ∈ c, intersection z (a.v j) =
      (w.map (Passage.count j)).sum + p.level s j - p.level t j := by
  induction h with
  | nil => exact ⟨0, fun j _ => by simp [intersection]⟩
  | @step s t f w h e _ ih =>
    obtain ⟨x,hx⟩ := p.edge h
    obtain ⟨y,hy⟩ := ih
    refine ⟨x + y,fun j hj => ?_⟩
    have k : intersection (x+y) (a.v j) = intersection x (a.v j) + intersection y (a.v j) :=
      DFunLike.congr_fun (map_add form x y) (a.v j)
    rw [k,hx j hj,hy j hj,List.map_cons,List.sum_cons,e]
    abel

include p in
theorem period {s : ℕ} {w : List Flag} (h : Walk c (banks q) s s w) :
    ∃ z, ∀ j ∈ c, intersection z (a.v j) = (w.map (Passage.count j)).sum := by
  obtain ⟨z,hz⟩ := p.walk h
  exact ⟨z,fun j hj => (hz j hj).trans (add_sub_cancel_right _ _)⟩

end Potentials

variable {lam : ℝ}
structure GluedCut (a : Cycles l) {W : Weak lam a.Point} (A : Spline.Area W) (c : L) where
  parts : Complement a.v id c
  plane : CutPlane a
  patches : Patches plane parts
  potentials : Potentials patches
  normal : c ≠ [] → (∃ f : ℕ → Bool, ∀ i ∈ c, f (banks parts i false) ≠ f (banks parts i true)) →
    (letI := A.measurable; NormalMap l W A.μ c.length (c.map l).sum)

variable {W : Weak lam a.Point} {A : Spline.Area W}
def GluedCut.dissection (d : GluedCut a A c) : Dissection a A c where
  parts := d.parts
  root := 0
  paths _ hi b := d.patches.paths hi b
  period _ h := d.potentials.period h
  normal ne split := by
    letI := A.measurable
    exact (d.normal ne split).distance

#print axioms Potentials.walk
#print axioms Potentials.period
#print axioms GluedCut.dissection
end
end Klein.Primitive.Lifted
