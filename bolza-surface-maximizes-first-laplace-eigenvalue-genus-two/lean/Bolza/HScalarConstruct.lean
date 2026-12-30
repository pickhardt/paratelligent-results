import HScalarField
import TwentyTrials

/-! # Choosing the raw representatives of the nine trial functions

The corrected fields use the original six-disk blend. Replacing the raw
representatives on null sets leaves all trial estimates intact and gives
the local equalities needed for differentiating the raw fields. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500

variable {d : ℕ}

def chartValue (M : Mat d) (code : ℝ → ℝ → Fin d → ℝ) (i : Fin d) (k : Fin 96)
    (z : Triangle.Plane) : ℝ :=
  transform M (Flag.word k) (code (Triangle.unparam z).1 (Triangle.unparam z).2) i

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def piecesRaw (M : Mat d) (hm : ∀ i, Measurable (M i)) (code : ℝ → ℝ → Fin d → ℝ)
    (hc : Measurable (fun z : Triangle.Plane => code z.1 z.2)) : Raw q M code := by
  refine ⟨fun i => q.newField (chartValue M code i),?_,?_⟩
  · intro i
    apply q.newField_meas
    intro k
    exact (measurable_pi_apply i).comp ((transform_meas M hm (Flag.word k)).comp
      (hc.comp Triangle.unparam_meas))
  · intro k
    filter_upwards [full_triangle,q.tile_interior k] with z hz hi
    exact fun i => q.newField_on (chartValue M code i) k hz hi

def piecesT := q.piecesRaw Mirrors.T measT Cub.Trace.T Cub.Trace.T_measurable
def piecesU := q.piecesRaw Mirrors.U measU Cub.Trace.U Cub.Trace.U_measurable
def piecesE := q.piecesRaw Mirrors.E measE Cub.Trace.E Cub.Trace.E_measurable

variable (r : ProgramIdentities) (a : q.MirrorIdentities)

def adjJT : Join (area ν) p .T 3 :=
  q.joined q.piecesT (q.piecesT.paint.squareT q.piecesT.meas) r.t axesT_word (q.overlaps transition_diff a.t)

def adjJU : Join (area ν) p .U 4 :=
  q.joined q.piecesU (q.piecesU.paint.squareU q.piecesU.meas) r.u axesU_word (q.overlaps transition_diff a.u)

def adjJE : Join (area ν) p .E 2 :=
  q.joined q.piecesE (q.piecesE.paint.squareE q.piecesE.meas) r.e axesE_word (q.overlaps transition_diff a.e)

def adjTrials : Trials q.res (area_volume ν) q.grid q.mirrors where
  t := q.adjJT r a
  u := q.adjJU r a
  e := q.adjJE r a
  lawT := q.piecesT.paint.equivariance (p:=(q.adjJT r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.adjJT r a).meas i)) q.mirrors q.step measT relT
  lawU := q.piecesU.paint.equivariance (p:=(q.adjJU r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.adjJU r a).meas i)) q.mirrors q.step measU relU
  lawE := q.piecesE.paint.equivariance (p:=(q.adjJE r a).poly)
    (fun i => MemLp.coeFn_toLp ((q.adjJE r a).meas i)) q.mirrors q.step measE relE
  baseT := q.piecesT.paint.base (p:=(q.adjJT r a).poly) (fun i => MemLp.coeFn_toLp ((q.adjJT r a).meas i))
  baseU := q.piecesU.paint.base (p:=(q.adjJU r a).poly) (fun i => MemLp.coeFn_toLp ((q.adjJU r a).meas i))
  baseE := q.piecesE.paint.base (p:=(q.adjJE r a).poly) (fun i => MemLp.coeFn_toLp ((q.adjJE r a).meas i))

def adjusted (trace : Thermal.DiskTrace ν p q.res.lam) : Realization ν p charts :=
  ⟨q.lengths,q.res,trace,q.orbit,q.adjTrials r a⟩

#print axioms adjJT
#print axioms adjTrials
#print axioms adjusted
end
end Bolza.Quasi.Surface.Layout
