import ZGauss
import ZStencil

/-! # Second jets for the Laplace stencil
The arc through each point has the velocity of a unit field of the
unscaled coframe and the acceleration from differentiating that field.
The connection vanishes at the center, so the two terms give the trace. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal
open ComplexTest.Cartan
variable {a b p : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}

variable {q : ℂ → ℂ} {m : ℂ}

def arc (V : ℂ → ℂ) := jetArc (V 0) (fderiv ℝ V 0 (V 0))
def directions (a b : ℂ → ℂ) (i : Bool) : ℝ → ℂ :=
  if i then arc (vy a b) else arc (vx a b)

theorem along_arc (d : ContDiffAt ℝ 2 u 0) {V : ℂ → ℂ} (v : DifferentiableAt ℝ V 0) :
    Tendsto (fun t : ℝ => ((u (arc V t) - u 0) + (u (arc V (-t)) - u 0)) / t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ (slope u V) 0 (V 0))) := by
  rw [slope_eq d v]
  exact arc_limit d _ _

theorem stencil_limit (h : DifferentiableOn ℂ q (ball 0 1))
    (e : q 0 = conj m) (sm : ‖m‖ < 1) (d : ContDiffAt ℝ 2 u 0) :
    Tendsto (stencil u (directions (Cartan.A q) (Cartan.B q)) 0)
      (𝓝[>] (0:ℝ)) (𝓝 (traceLap u (Cartan.A q) (Cartan.B q))) := by
  obtain ⟨ha,hb,nz,_⟩ := center_data h e sm
  have c := (along_arc d (vx_diff ha hb nz)).add (along_arc d (vy_diff ha hb nz))
  refine c.congr' (Eventually.of_forall fun t => ?_)
  simp only [stencil,directions,Bool.false_eq_true,if_false,if_true,← add_div,add_assoc]

theorem normalized (h : DifferentiableOn ℂ q (ball 0 1))
    (e : q 0 = conj m) (sm : ‖m‖ < 1) (d : ContDiffAt ℝ 2 u 0)
    (k : curvature (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) = -1) :
    traceLap u (Cartan.A q) (Cartan.B q) * (1-‖m‖^2) + 1 =
      Coframe.area (Real.exp (u 0)) m := by
  rw [Coframe.area_eq]
  rw [scaled_curvature h e sm d] at k
  have w := (div_eq_iff (by positivity : Real.exp (u 0)^2 ≠ 0)).mp k
  have r := Cartan.transport h e sm
  linear_combination r - (1-‖m‖^2) * w

#print axioms stencil_limit
#print axioms normalized
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
