import TwentyGlue
import TwentyDifferentiable
import TwentySquare

/-! # The nine scalar trial functions from two sets of identities

The register identities are statements on the base rectangle alone.
The reflection identities compare each primary expansion with the
active neighbors selected by the center classification. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

structure ProgramIdentities : Prop where
  t : Registers Cub.Trace.T bareT
  u : Registers Cub.Trace.U bareU
  e : Registers Cub.Trace.E bareE

structure MirrorIdentities : Prop where
  t : q.Reflections .T axesT
  u : q.Reflections .U axesU
  e : q.Reflections .E axesE

variable (r : ProgramIdentities) (a : q.MirrorIdentities)

def jt : Join (area ν) p .T 3 :=
  q.joined q.t (q.t.paint.squareT q.t.meas) r.t axesT_word (q.overlaps transition_diff a.t)

def ju : Join (area ν) p .U 4 :=
  q.joined q.u (q.u.paint.squareU q.u.meas) r.u axesU_word (q.overlaps transition_diff a.u)

def je : Join (area ν) p .E 2 :=
  q.joined q.e (q.e.paint.squareE q.e.meas) r.e axesE_word (q.overlaps transition_diff a.e)

def trials : Trials q.res (area_volume ν) q.grid q.mirrors where
  t := q.jt r a
  u := q.ju r a
  e := q.je r a
  lawT := q.t.paint.equivariance (p:=(q.jt r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.jt r a).meas i)) q.mirrors q.step measT relT
  lawU := q.u.paint.equivariance (p:=(q.ju r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.ju r a).meas i)) q.mirrors q.step measU relU
  lawE := q.e.paint.equivariance (p:=(q.je r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.je r a).meas i)) q.mirrors q.step measE relE
  baseT := q.t.paint.base (p:=(q.jt r a).poly) (fun i => MemLp.coeFn_toLp ((q.jt r a).meas i))
  baseU := q.u.paint.base (p:=(q.ju r a).poly) (fun i => MemLp.coeFn_toLp ((q.ju r a).meas i))
  baseE := q.e.paint.base (p:=(q.je r a).poly) (fun i => MemLp.coeFn_toLp ((q.je r a).meas i))

def realization (trace : Thermal.DiskTrace ν p q.res.lam) : Realization ν p charts :=
  ⟨q.lengths,q.res,trace,q.orbit,q.trials r a⟩

#print axioms jt
#print axioms trials
#print axioms realization
end
end Bolza.Quasi.Surface.Layout
