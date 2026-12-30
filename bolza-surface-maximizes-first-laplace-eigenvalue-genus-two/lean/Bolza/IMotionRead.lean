import IMotionPath
import ExactLoops
import Markings
import IPeriodPair

/-! # The common transport matrix

The product identifies the endpoints before any lift or differential
is chosen. Its homological action is known up to the orientation sign.
Each moving contour is a free homotopy in the model fiber and hence has
the same reading as at zero, expressed in the initial homology basis. -/
namespace Bolza.Geo.WideFamily
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
attribute [local instance] TwoCharts.Product.fiberSpace
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

def CycleAction (c : IntegralHomology) (a : Wide.Parameters) (e : Change) : Prop :=
  ∀ Y, Wide.Motion a Y → ∀ i,
    c.read (target a) ((target a).loop (circles i).x (Y i 1)) =
      transpose e (c.read Quintic.base (Quintic.base.loop (circles i).x (circles i).y))

def Signed (e : Change) : Prop :=
  (∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
    (∀ u v, symplectic u v = -symplectic (e u) (e v))

theorem transport_matrix (c : IntegralHomology) (a : Wide.Parameters) (eh : ClassicalEhresmann) :
    ∃ e : Change, Signed e ∧ CycleAction c a e := by
  obtain ⟨t⟩ := product a eh
  letI := model_t2 t
  letI := model_compact t
  obtain ⟨e,sign,action⟩ := c.cycles.natural _ _ _ (origin t) (terminal t)
  refine ⟨e,sign,?_⟩
  intro Y h i
  have free := c.cycles.free _ _ (origin t) (loop t i Y) (loop_cont h t i) (loop_closed h t i)
  have stop : Continuous (loop t i Y 1) :=
    (loop_cont h t i).comp (f := fun u => ((1 : unitInterval),u))
      (continuous_const.prodMk continuous_id)
  have read := action (loop t i Y 1) stop (loop_closed h t i 1)
  rw [← free,loop_origin h t i,loop_terminal h t i] at read
  exact read

def periodsAt (s : Separate) (a : Wide.Parameters) (u v : ℂ) :=
  (s.paths (target a)).period (fun z => u+v*z)

variable {s : Separate} {a : Wide.Parameters} {e : Change}

theorem read_period (pr : Natural.Primitives s.hom s.paths) (c : CycleAction s.hom a e)
    {Y : Wide.Lifts} (h : Wide.Motion a Y) (u v : ℂ) (i : Fin 4) :
    (∑ j, (s.hom.read Quintic.base (Quintic.base.loop (circles i).x (circles i).y) j : ℂ) *
      Change.complexify e (periodsAt s a u v) j) = Wide.periods Y u v i := by
  rw [dual,← c Y h i]
  exact pr.integrate (target a) (fun z => u+v*z) ((target a).linear_first u v)
    (circles i).x (Y i 1) (endpoint_regular h i)

#print axioms transport_matrix
#print axioms read_period
end
end Bolza.Geo.WideFamily
