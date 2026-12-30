import NineteenColumns
import NineteenActionOrbit
import NineteenAction
import NineteenTilesDisk
import NineteenCode
import NineteenCluster

/-! # Identification on the fundamental triangle suffices for all nine norms -/
namespace Bolza.Quasi.Surface
open Lens MeasureTheory Mirrors
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 19000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {p : X → ℂ → X} {μ : Measure X} [IsFiniteMeasure μ]

structure Trials (s : Resolution μ p) (vol : μ.real Set.univ = 4*Real.pi)
    (g : TriangleCover (s.model vol) Triangle.P Triangle.Q) (frame : Frame μ) where
  t : Join μ p .T 3
  u : Join μ p .U 4
  e : Join μ p .E 2
  lawT : Law frame t.poly Mirrors.T
  lawU : Law frame u.poly Mirrors.U
  lawE : Law frame e.poly Mirrors.E
  baseT : Base g.tiles t.poly Cub.Trace.T
  baseU : Base g.tiles u.poly Cub.Trace.U
  baseE : Base g.tiles e.poly Cub.Trace.E

namespace Trials
variable {s : Resolution μ p} {vol : μ.real Set.univ = 4*Real.pi}
    {g : TriangleCover (s.model vol) Triangle.P Triangle.Q} {frame : Frame μ}
    (a : Trials s vol g frame)

def input (centered : ∀ x, p x 0 = x) (words : Words g.tiles frame) :
    Lens.Input (withZero s.lam) where
  model := s.model vol
  T := a.t.fields s vol centered
  U := a.u.fields s vol centered
  E := a.e.fields s vol centered
  aT := tAction frame a.lawT
  aU := uAction frame a.lawU
  aE := eAction frame a.lawE
  normT := (tile (j:=0) orthT (orbit g frame words a.lawT a.baseT) Cub.Trace.densityT).trace
  normU := (tile (j:=2) orthU (orbit g frame words a.lawU a.baseU) Cub.Trace.densityU).trace
  normE := (tile (j:=3) orthE (orbit g frame words a.lawE a.baseE) Cub.Trace.densityE).trace

include a in
theorem cluster (centered : ∀ x, p x 0 = x) (words : Words g.tiles frame)
    (budget : Budget s.lam) : Nonempty (Cluster s.lam) :=
  (a.input centered words).bands.fullSpectrum budget s.ordered
#print axioms input
#print axioms cluster
end Trials
end
end Bolza.Quasi.Surface
