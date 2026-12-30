import VTrial
import VSpace

/-! The differential and trace data of the trial section on the fixed cut. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

theorem trial_trace (n : Face) (s : Wall) (b : Bool) (y : ℝ) :
    traceAt (trialField n) s b y = observe n s b y := by
  cases b
  · simp [traceAt,observe,unitScale,sample,trialField]
  · simp only [traceAt,observe,unitScale,if_true,normalLine]

theorem trial_gradient (n : Face) (z : ℂ) (i : Bool) :
    gradient (trialField n) z i = carrier n (physicalFirst z i) := by
  rw [gradient,firstLine,physicalFirst,map_smul]

theorem trial_hessian (n : Face) (z : ℂ) (i j : Bool) :
    hessianAt (trialField n) z i j = carrier n (physicalSecond z i j) := by
  simp only [hessianAt,secondLine,firstLine,physicalSecond,map_smul,map_sub]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}

namespace Space
variable {a : Space H g} (h : a.SmoothFields)

def SmoothFields.sectionF : H := (h trialField trialSmooth).choose

theorem SmoothFields.rep : a.Represents trialField h.sectionF :=
  (h trialField trialSmooth).choose_spec

def SmoothFields.banks : Banks a.domain h.sectionF where
  edges := segments
  read := a.read
  isometry := a.edgeNorm
  first := by
    intro b
    filter_upwards [h.rep.left b] with p hp
    rw [hp,trial_trace]
  second := by
    intro b
    filter_upwards [h.rep.right b] with p hp
    rw [hp,trial_trace]

def SmoothFields.triangulate (c : Constants μ a.spectrum a.repr) :
    Triangulation H μ ν g where
  domain := a.domain
  spectrum := a.spectrum
  chamber := chamber
  f := h.sectionF
  banks := h.banks
  eval := a.eval
  value := by
    filter_upwards with x
    rw [h.rep.value,trial]
    rfl
  alongX := by
    filter_upwards with x
    rw [trial]
    exact (h.rep.first x false).trans (trial_gradient x.1 x.2.val false)
  alongY := by
    filter_upwards with x
    rw [trial]
    exact (h.rep.first x true).trans (trial_gradient x.1 x.2.val true)
  hess := a.hess
  second := a.second
  connection := by
    filter_upwards [h.rep.second] with x hx
    intro i j
    rw [hx,trial,trial_hessian]
    rfl
  repr := a.repr
  isometry := a.isometry
  inclusion := a.inclusion
  laplace := a.laplace
  constants := c

#print axioms trial_hessian
#print axioms SmoothFields.triangulate
end Space
end
end Klein.Stability.Tiles.Triangulation.Standard
