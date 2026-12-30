import GExtrema
import GAreaJac
import GCodazzi
import WMarking

/-! # Two curvature formulas for one intermediate metric

For the field A(v) = v + b · conjugate(v), K b denotes the curvature
of g(A·, A·). A centered disk is normal to first order at the origin.
Thus the antisymmetric covariant derivative of A vanishes exactly
when its ordinary derivative in this frame is symmetric in the two
arguments. The common scale of both directions cancels.

The three geometric identities below are external inputs. They are
stated for arbitrary smooth positive changes, independently of any
period basis, trial functions, spectral parameters or error bounds.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p r : X → ℂ → X} {μ σ : Measure X} {c : Tube.Centered p}

def FrameRegular (c : Tube.Centered p) (b : X → ℂ) : Prop :=
  ∀ x, localCoefficient c b x 0 = b x ∧ ContDiffAt ℝ 2 (localCoefficient c b x) 0

def Codazzi (c : Tube.Centered p) (b : X → ℂ) : Prop :=
  ∀ x v w, fderiv ℝ (localCoefficient c b x) 0 v * star w =
    fderiv ℝ (localCoefficient c b x) 0 w * star v

/-- The curvature and volume laws on two marked hyperbolic atlases.
The measure μ is unnormalized area. The measure σ is probability area. -/
structure HyperbolicLaws (c : Tube.Centered p) (μ σ : Measure X) (r : X → ℂ → X) where
  K : (X → ℂ) → X → ℝ
  codazzi : ∀ b : X → ℂ, (∀ x, ‖b x‖ < 1) → FrameRegular c b → Codazzi c b →
    ∀ x, K b x * planarDet (fun z => z + b x * star z) = -1
  conformal : ∀ (b : X → ℂ) (u : X → ℝ), (∀ x, ‖b x‖ < 1) → FrameRegular c b → C2 p u →
    Change p r b u → ∀ x, K b x = Real.exp (2*u x) * (-1 - lap r u x)
  areaChange : ∀ (b : X → ℂ) (u : X → ℝ), (∀ x, ‖b x‖ < 1) → FrameRegular c b → C2 p u →
    ∀ a : Change p r b u, μ.withDensity (fun x => ENNReal.ofReal |planarDet (a.jacobian x)|) =
      ENNReal.ofReal (4*Real.pi) • σ

namespace HyperbolicLaws
variable (laws : HyperbolicLaws c μ σ r) {b : X → ℂ} {u : X → ℝ}
    (form : Weight.AnalyticSection p (Poincare.Center.square c) b)
    (small : ∀ x, ‖b x‖ < 1) (hu : C2 p u) (ch : Change p r b u)

include laws form small hu ch in
theorem equation (x : X) :
    jac (b x) (u x) * lap r u x + jac (b x) (u x) = 1 := by
  have reg : FrameRegular c b := fun t =>
    ⟨(analytic_codazzi c form t).1,(analytic_codazzi c form t).2.1⟩
  have symm : Codazzi c b := fun t => (analytic_codazzi c form t).2.2
  have d := laws.codazzi b small reg symm x
  rw [det_bel,laws.conformal b u small reg hu ch x] at d
  unfold jac
  linarith only [d]

include laws in
def correction (form : Weight.AnalyticSection p (Poincare.Center.square c) b)
    (small : ∀ x, ‖b x‖ < 1) (hu : C2 p u) (ch : Change p r b u)
    (cont : Continuous u) : ConformalChange μ σ b where
  u := u
  op x := jac (b x) (u x) * lap r u x
  continuous := cont
  curvature := laws.equation form small hu ch
  minimum x hx := by
    apply mul_nonpos_of_nonneg_of_nonpos _ (lap_min (ch.center_scaled c) (ch.transfer hu) x hx)
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (b x),small x])) (Real.exp_pos _).le
  maximum x hx := by
    apply mul_nonneg _ (lap_max (ch.center_scaled c) (ch.transfer hu) x hx)
    exact mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (b x),small x])) (Real.exp_pos _).le
  change := ch.area (fun x => (small x).le) (laws.areaChange b u small
    (fun x => ⟨(analytic_codazzi c form x).1,(analytic_codazzi c form x).2.1⟩) hu ch)

#print axioms equation
#print axioms correction
end HyperbolicLaws
end
end Bolza.Quasi.Surface
