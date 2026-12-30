import ZRead
import ZVolume
import ZVariational

/-! # The variational eigenvalue on the deformed quartic
Scalar functions live on the closed curve. Vectors are measured on the
chambers, which supply the orthonormal frames used to store their entries. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame
namespace Changed
variable {u : UpperUniformization} {g : ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}


def smooth (u : UpperUniformization) (f : KleinCurve → ℝ) :=
  ContDiffOn ℝ 2 (diskRead u f) (ball 0 1)

theorem cont_place (u : UpperUniformization) : Continuous u.placeMap := by
  change Continuous u.data.placePoint
  rw [← u.data.placed]
  exact point_cont _

variable (s : ScalarInputs u g) (m : Faces → ℂ) (w : KleinCurve → ℝ)
def frames (u : UpperUniformization) (m : Faces → ℂ) (w : KleinCurve → ℝ) :=
  rescaledArea μ (w ∘ u.placeMap) m

def volumeOn (u : UpperUniformization) (m : Faces → ℂ) (w : KleinCurve → ℝ) :=
  Measure.map u.placeMap (frames u m w)

def grad (f : KleinCurve → ℝ) (x : Faces) :=
  Coframe.dual (Real.exp (w (u.placeMap x))) (m x) (originalGrad s f x)

def eigen := firstValue (volumeOn u m w) (frames u m w) (smooth u) (grad s m w)

theorem smooth_one : smooth u (fun _ => 1) := contDiffOn_const

theorem grad_one (x : Faces) : grad s m w (fun _ => 1) x = 0 := by
  have e : originalGrad s (fun _ => 1) x = 0 := by
    apply Complex.ext <;> simp [originalGrad,Function.comp_def,diskRead]
  rw [grad,e]
  simp [Coframe.dual,Stability.shear]

variable {m w}
theorem local_smooth (hw : smooth u w) (x : Faces) :
    ContDiffAt ℝ 2 ((w ∘ u.placeMap) ∘ (generator s).seed.disks.pt x) 0 := by
  have i := mem_ball_zero_iff.mpr (chart_in s x (z:=0) (by simp))
  have h := (hw.contDiffAt (isOpen_ball.mem_nhds i)).comp 0 (centerChart_smooth s x)
  apply h.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  simp only [Function.comp_apply,chart_projects s x (mem_ball_zero_iff.mp hz)]
  rfl

theorem integrate (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1) (hw : smooth u w)
    {f : KleinCurve → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂volumeOn u m w) =
     ∫ x, Coframe.area (Real.exp (w (u.placeMap x))) (m x) * f (u.placeMap x) ∂μ := by
  rw [volumeOn,integral_map (cont_place u).aemeasurable hf.aestronglyMeasurable]
  exact integral_scaled μ ((read_continuous hw).comp (cont_place u)).measurable
    hm.measurable sm _

#print axioms local_smooth
#print axioms integrate
end Changed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
