import HRaw
import HGramSpace
import HChosen

/-! # The normalized frame on the chosen quintic -/
namespace Bolza.Crossing.RawCurve
open ChartTensor MeasureTheory Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 21000

variable {X : Geo.Moduli} {M : Uniformized X} (s : RawCurve M)

theorem exists_frame : ∃ A : Frame, s.Orthonormal A :=
  raw_normalize (fun i => (s.raw i).value) s.mem (raw_independent M s.charts s.raw s.values)

def matrix : Frame := s.exists_frame.choose

def pair := unitPair M.ν s.meas (s.combine s.matrix)

def normalized (h : M.Y.Normal) : CurveInputs M := by
  let b := h.1.choose
  let c := h.1.choose_spec.choose
  let l := h.1.choose_spec.choose_spec.choose
  let e := h.1.choose_spec.choose_spec.choose_spec.choose
  exact ⟨b,c,l,e,h.1.choose_spec.choose_spec.choose_spec.choose_spec,h.2.1,h.2.2,
    s.meas,s.t,s.charts,s.exchange,s.finite,s.infinity,
    s.combine s.matrix,s.matrix,s.combine_value s.matrix,s.combine_iso s.matrix s.exists_frame.choose_spec⟩

#print axioms exists_frame
#print axioms normalized
end
end Bolza.Crossing.RawCurve
