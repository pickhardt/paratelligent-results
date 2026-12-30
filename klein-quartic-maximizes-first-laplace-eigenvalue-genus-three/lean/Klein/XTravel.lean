import XDevelop
import XMeet

/-! Each oriented wall gives a motion taking the arclength axis to
its developed copy in the disk. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

def travelMotion (n : ℕ) := (chartMotion n).comp (intoWall n)

theorem travel_eq (n : ℕ) (x : ℝ) :
    (travelMotion n).atZ (axisCurve x) = (chartMotion n).atZ (geo n x) :=
  (chartMotion n).comp_apply (intoWall n) (W_inside (x,0))

#print axioms travel_eq
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
