import ADrawCover
import APath

/-! # One plane and one integral deck class for all multicurves -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

open Pf Pf.Homology Short Passage
structure TopologyOn (a : Anchored D) where
  [space : TopologicalSpace C.Point]
  hausdorff : T2Space C.Point
  continuous : ContinuousOn (C.proj a.origin) {p | upper p}

variable {a : Anchored D}

def TopologyOn.plane (T : TopologyOn a) : CutPlane C where
  x := a.origin
  space := T.space
  hausdorff := T.hausdorff
  continuous := T.continuous
  homology γ := D.ab (a.identify.symm γ)

variable {lam : ℝ} {W : Weak lam C.Point}
structure Banks (T : TopologyOn a) (A : Spline.Area W) (c : L) where
  parts : Complement C.v id c
  patches : Patches T.plane parts
  potentials : Potentials patches
  normal : c ≠ [] → (∃ f : ℕ → Bool, ∀ i ∈ c, f (banks parts i false) ≠ f (banks parts i true)) →
    (letI := A.measurable; NormalMap l W A.μ c.length (c.map l).sum)

def Banks.cut {T : TopologyOn a} {A : Spline.Area W} {c : L} (b : Banks T A c) :
    Dissection C A c :=
  (GluedCut.mk b.parts T.plane b.patches b.potentials b.normal).dissection

#print axioms Banks.cut
end
end Klein.Pants.Weave.Paving
