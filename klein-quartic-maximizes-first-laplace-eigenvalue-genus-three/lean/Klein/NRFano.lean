import NGGroup
import NRCensus
import NRSteps
/-! The two explicit tangent models use the same orthonormal seven-point
basis, with opposite signs on the incidence transformation. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

open ComplexColumn (item labelled)

def six (s : Bool) : Six (Projective.table Projective.relative Projective.unit) s where
  R g := image s (act (item g))
  orthogonal g h i j := by
    refine pair s (act (item g)) (act (item h)) (act (item (Projective.relative g h)))
      (preserve s _ (Projective.named _)) ?_ i j
    intro x
    rw [← compose _ _ (Projective.named _) (Projective.named _),Projective.times_relative]
  character g := by
    change _ = weight s (Projective.cls g)
    rw [← labelled]
    exact traces _ _ (Projective.named g)

#print axioms six

end
end Klein.Stability.Symmetry.Fano

