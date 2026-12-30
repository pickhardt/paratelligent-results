import HCurve
import HSheetNorm
import HChangeStereo

/-! Assemble the normalized crossing data from centered disk charts. -/
namespace Bolza.Crossing.CurveInputs
open ChartTensor MeasureTheory Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 25000

variable {X : Geo.Moduli} {M : Uniformized X} (s : CurveInputs M)

def toCurveForms (spectral : Expansion s.pair M.gap) : CurveForms M := by
  letI := M.diffuse
  have h : M.SheetCharts s.t := s.charts
  refine ⟨s.b,s.c,s.l,s.e,s.fiber,s.roots,s.unitRoot,s.pair,
    unitFrames s.meas s.forms M.charts,fun _ _ => rfl,spectral,
    s.A,changeOfFrame s.A,s.isometric.compatible s.localJets,s.isometric,
    (fun i => (s.forms i).jet_meas s.meas 0),(fun i => (s.forms i).jet_meas s.meas 1),
    s.t,M.sheet_norm_measurable h,M.sheet_nonzero h,M.sheetMeasure_of_charts h,s.atlas,?_⟩
  intro z w hw n
  obtain ⟨Z,y,g,a,b,u,k,r,v,G,j⟩ := s.sectionJets z w hw n
  exact ⟨Z,y,g,a,b,u,k,r,v,G,fun i l _ => j i l⟩

#print axioms toCurveForms
end
end Bolza.Crossing.CurveInputs
