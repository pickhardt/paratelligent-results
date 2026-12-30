import TwentyMark
import TwentyCodeLaw
import TwentyPaint
import TwentyEmb
import NineteenRealization

/-! # The nine raw fields on a marked surface

The input specifies which disk transformations descend at one center.
The orbit, tile permutations and all values of the raw fields are constructed.
No eigenfunction approximation or gluing data are used in this step. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Mirrors Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}

structure Layout (ν : Measure X) [IsProbabilityMeasure ν] (p : X → ℂ → X)
    (_centered : Tube.Centered p) (_charts : ∀ x, Disk.Chart ν (p x)) where
  lengths : PeriodDisk.BolzaSystole p
  res : Resolution (area ν) p
  center : X
  mark : Mark (p center)

namespace Layout
variable {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) {d : ℕ}

def mirrors := q.mark.frame centered q.lengths charts
omit [T2Space X] in
theorem lift : Lifts (p q.center) (q.mirrors.g 0) (q.mirrors.g 1) (q.mirrors.g 2) :=
  q.mark.lift centered q.lengths charts
omit [T2Space X] in
theorem iso : Isometric p q.mirrors := q.mark.isometric centered q.lengths charts

def orbit : SectorOrbit (area ν) p :=
  atlas96 (f:=q.mirrors) q.lift centered charts q.lengths

def grid : TriangleCover (q.res.model (area_volume ν)) Triangle.P Triangle.Q :=
  triangleAtlas ν q.res q.lengths q.orbit charts

theorem step (i k z) : q.mirrors.g i (q.grid.chart k z) = q.grid.chart (Flag.perm i k) z := by
  rw [Flag.perm_apply]
  exact Frame.step (f:=q.mirrors) (q.lift.relations (onto_center centered q.center))
    i k (p q.center (Triangle.cpx z))

structure Raw (M : Mat d) (code : ℝ → ℝ → Fin d → ℝ) where
  val : Fin d → X → ℝ
  meas : ∀ i, Measurable (val i)
  paint : Painted q.grid M code val

def build (M : Mat d) (hm : ∀ i, Measurable (M i)) (code : ℝ → ℝ → Fin d → ℝ)
    (hc : Measurable (fun z : Triangle.Plane => code z.1 z.2)) : Raw q M code := by
  have e := Mirrors.paint q.grid (emb q.res q.lengths q.orbit charts)
    (sub_tile q.res q.lengths q.orbit charts) Flag.word M hm code hc
  exact ⟨e.choose,e.choose_spec.1,e.choose_spec.2⟩

def t := q.build Mirrors.T measT Cub.Trace.T Cub.Trace.T_measurable
def u := q.build Mirrors.U measU Cub.Trace.U Cub.Trace.U_measurable
def e := q.build Mirrors.E measE Cub.Trace.E Cub.Trace.E_measurable

#print axioms step
#print axioms t
#print axioms u
#print axioms e
end Layout
end
end Bolza.Quasi.Surface
