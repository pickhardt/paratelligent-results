import NRTable
import NRAction
/-! Character computation for the projective enumeration. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

open Klein.Column (group)
def verified (g : Column.G) : Bool :=
  decide (count (act g) = (expect (Projective.label g)).2 ∧
    ∀ x, (act g (point x)).1 = (expect (Projective.label g)).1)

set_option maxHeartbeats 180000000 in
theorem census : group.all verified = true := by decide +kernel

theorem traces (s : Bool) (g : Column.G) (h : g ∈ group) :
    ∑ i, image s (act g) i i = weight s (Projective.label g) :=
  by
    apply character
    unfold good
    exact of_decide_eq_true (List.all_eq_true.mp census g h)

#print axioms traces

end
end Klein.Stability.Symmetry.Fano

