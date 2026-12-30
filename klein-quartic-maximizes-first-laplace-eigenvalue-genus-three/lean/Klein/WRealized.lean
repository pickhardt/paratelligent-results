import WQuartic
import WDetect
import WClosure
import WFaithful
import WControl
import WRange
import WOneFace
import WIntegrate
import WLowMode
import WNatural
import WSobolev
import WScalar

/-! # Analysis on the quartic from scalar data

The comparison uses a sixteen-dimensional real fibre. Its component
operators and the identifications needed to take their norms are
constructed from the scalar data below. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

structure ScalarInputs (u : UpperUniformization) (g : ℝ) where
  spectrum : Spectrum u g
  divergence : ChamberGauss
  estimate : SobolevBound
  finite_bochner : ∀ w ∈ smoothSpan spectrum.eigenbasis, H2 w.val = ‖delta w.val‖^2 + G2 w.val

namespace ScalarInputs
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

include s
theorem laws : Laws := s.divergence.all.laws

theorem faithful : Function.Injective includeL :=
  s.divergence.all.injective s.spectrum.eigenbasis.dense_domain

theorem bochner : Bochner :=
  s.spectrum.eigenbasis.bochner s.laws s.faithful s.finite_bochner

theorem graph : Graph where
  closed_jet := s.faithful
  solve := s.spectrum.eigenbasis.solve (control s.spectrum.cutBasis s.laws s.bochner)
  bochner := s.bochner

def coding : Coding := ⟨s.graph,s.spectrum.cutBasis,edgeBasis⟩

def analysis : Analysis (ColumnSpace Bulk) g :=
  let c := s.coding
  let a := s.laws
  let b := s.spectrum.eigenbasis
  (c.reader a).analysis (c.system a b) pole_measurable (c.unit a b) (c.smooth a)
    (c.natural a s.estimate.values) (fun i _ => c.low a b i (s.spectrum.lift i))

#print axioms graph
#print axioms analysis
end ScalarInputs
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
