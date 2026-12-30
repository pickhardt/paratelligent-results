import BWordEdge
/-! A crossing triple has intrinsic boundary labels. The hexagon needs
metric data only when both triangular words are nontrivial. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Anchored

structure Polygons (a : Anchored D) (J : Frames a) (m : Marks C i j k) where
  short : ∀ b, a.Contour J m m.faceDir (m.tri b) 3
  long : (∀ b, a.element m (m.tri b) ≠ 1) →
    a.Contour J m (!m.faceDir) m.six.reverse 6

namespace Polygons
variable {m : Marks C i j k} (P : a.Polygons J m)
include P
def triangle (b : Bool) : Border a.sheets m m.faceDir (m.tri b) 3 (a.small m b) :=
  (P.short b).border

def hexagon (h : ∀ b, a.small m b ≠ none) :
    Border a.sheets m (!m.faceDir) m.six.reverse 6 (a.large m) :=
  (P.long (fun b x => h b ((a.trivial _ _).mpr x))).border

#print axioms hexagon
end Polygons
end Anchored
end
end Klein.Pants.Weave.Paving

