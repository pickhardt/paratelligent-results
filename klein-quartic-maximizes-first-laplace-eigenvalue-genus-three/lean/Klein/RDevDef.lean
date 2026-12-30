import RMobDef
import QDSection

/-! A single holomorphic immersion on the unit disk supplies all
centered lifts by moving the origin and orienting both planes. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

structure Uniformizer where
  F : ℂ → Triple
  hol : ∀ i, DifferentiableOn ℂ (fun z => F z i) (_root_.Metric.ball 0 1)
  valid : ∀ z, ‖z‖ < 1 → Cone (F z)
  immersion : ∀ z, ‖z‖ < 1 → regular (F z) (velocity F z)

def Uniformizer.chart (u : Uniformizer) (f : Motion) (e : Bool) (z : ℂ) :=
  orientTriple e (u.F (f.atZ (direct e z)))

end
end Klein.Stability.Tiles.Triangulation
