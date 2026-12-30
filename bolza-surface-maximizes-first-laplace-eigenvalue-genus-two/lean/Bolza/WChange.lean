import NineteenCalculus
import EighteenLinear
import Mathlib.Analysis.Complex.Basic

/-! # Chain rule in the marked chart

The derivative in the forward direction has Beltrami coefficient μ.
The inverse chart makes the same scalar C² for the deformed metric.
Both covector identities are consequences of this one chart change. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Deformation
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

variable {X : Type} {p r : X → ℂ → X} {f : X → ℝ}

structure Change (p r : X → ℂ → X) (b : X → ℂ) (u : X → ℝ) where
  forward : X → ℂ → ℂ
  backward : X → ℂ → ℂ
  jacobian : X → ℂ →L[ℝ] ℂ
  factor : X → ℂ
  factor_norm : ∀ x, ‖factor x‖ = Real.exp (u x)
  formula : ∀ x z, jacobian x z = factor x * (z + b x * star z)
  origin : ∀ x, forward x 0 = 0
  derivative : ∀ x, HasFDerivAt (forward x) (jacobian x) 0
  push : ∀ x, (fun z => Tube.scaled r x (forward x z)) =ᶠ[𝓝 0] Tube.scaled p x
  center : ∀ x, backward x 0 = 0
  smooth : ∀ x, ContDiffAt ℝ 2 (backward x) 0
  pull : ∀ x, (fun z => Tube.scaled p x (backward x z)) =ᶠ[𝓝 0] Tube.scaled r x

namespace Change
variable {b : X → ℂ} {u : X → ℝ} (a : Change p r b u)

include a in
theorem transfer (h : C2 p f) : C2 r f := by
  intro x
  have old : ContDiffAt ℝ 2 (chart p f x) (a.backward x 0) := by rw [a.center]; exact h x
  apply (old.comp 0 (a.smooth x)).congr_of_eventuallyEq
  filter_upwards [a.pull x] with z e
  exact congrArg f e.symm

private theorem adjoint (g k m z : ℂ) :
    ⟪g, k * (z + m * star z)⟫_ℝ =
      ⟪star k * g + m * star (star k * g), z⟫_ℝ := by
  change (k * (z + m * star z) * star g).re =
    (z * star (star k * g + m * star (star k * g))).re
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

def transformed (f : X → ℝ) (x : X) := star (a.factor x) * grad r f x

theorem covector (h : C2 p f) (x : X) :
    grad p f x = a.transformed f x + b x * star (a.transformed f x) := by
  have new : HasFDerivAt (chart r f x) (innerSL ℝ (grad r f x)) (a.forward x 0) := by
    rw [a.origin]
    exact ((a.transfer h).cOne x).2
  have chain := (new.comp 0 (a.derivative x)).congr_of_eventuallyEq
    (show chart p f x =ᶠ[𝓝 0] (chart r f x ∘ a.forward x) from
      (a.push x).mono fun _ e => congrArg f e.symm)
  have k := (h.cOne x).2.unique chain
  apply ext_inner_right ℝ
  intro z
  rw [← innerSL_apply,k,ContinuousLinearMap.comp_apply,innerSL_apply,a.formula,adjoint]
  rfl

theorem scale (f : X → ℝ) (x : X) :
    ‖a.transformed f x‖^2 = Real.exp (2*u x)*‖grad r f x‖^2 := by
  rw [transformed,norm_mul,norm_star,a.factor_norm,mul_pow,two_mul,Real.exp_add,sq]

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ σ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure σ]

def test (old : Calculus μ p) (new : Calculus σ r) (h : C2 p f)
    (mean : (∫ x, f x ∂μ) = 0) : Test μ σ r := by
  have e := a.transfer h
  have k := (old.intrinsic f h).1
  exact ⟨f,grad r f,e.cOne,continuous_int k,continuous_int (k.pow 2),mean,
    continuous_int k,continuous_int (k.pow 2),continuous_int (new.intrinsic f e).2.1⟩

#print axioms covector
#print axioms scale
#print axioms test
end Change
end
end Bolza.Quasi.Surface
