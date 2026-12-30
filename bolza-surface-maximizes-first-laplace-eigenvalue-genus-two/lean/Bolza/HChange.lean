import FifteenCurve
import HChangeCoeffs

/-! # The tensor coordinate change for a nonsingular frame -/
namespace Bolza.Crossing
open ChartTensor
noncomputable section
set_option Elab.async false

theorem compatible_changeOfFrame {A : Frame} (h : A.det ≠ 0) :
    Compatible A (changeOfFrame A) := recover_pair h

theorem exists_compatible {A : Frame} (h : A.det ≠ 0) :
    ∃ C : ChartTensor.Change, Compatible A C :=
  ⟨changeOfFrame A,compatible_changeOfFrame h⟩

#print axioms compatible_changeOfFrame
#print axioms exists_compatible
end
end Bolza.Crossing
