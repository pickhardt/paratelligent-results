import WChange
import SeventeenShortest
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The Beltrami equation in centered charts

The complex-linear and conjugate-linear parts of the real derivative
depend on the chosen frames. The norm of the defect in the Beltrami
equation is intrinsic. Continuity of this one scalar suffices to
extend the almost-everywhere equation to every chart center.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {X : Type} {p r : X → ℂ → X}

structure SmoothCharts (p r : X → ℂ → X) where
  forward : X → ℂ → ℂ
  backward : X → ℂ → ℂ
  jacobian : X → ℂ →L[ℝ] ℂ
  origin : ∀ x, forward x 0 = 0
  derivative : ∀ x, HasFDerivAt (forward x) (jacobian x) 0
  push : ∀ x, (fun z => Tube.scaled r x (forward x z)) =ᶠ[𝓝 0] Tube.scaled p x
  center : ∀ x, backward x 0 = 0
  smooth : ∀ x, ContDiffAt ℝ 2 (backward x) 0
  pull : ∀ x, (fun z => Tube.scaled p x (backward x z)) =ᶠ[𝓝 0] Tube.scaled r x
  forward_smooth : ∀ x, ContDiffAt ℝ 3 (forward x) 0

namespace SmoothCharts
variable (a : SmoothCharts p r)

def linear (x : X) := (a.jacobian x 1 - Complex.I * a.jacobian x Complex.I) / 2
def anti (x : X) := (a.jacobian x 1 + Complex.I * a.jacobian x Complex.I) / 2
def defect (b : X → ℂ) (x : X) := ‖a.anti x - a.linear x * b x‖
def logScale (x : X) := Real.log ‖a.linear x‖

theorem decompose (x : X) (z : ℂ) :
    a.jacobian x z = a.linear x * z + a.anti x * star z := by
  have split : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [← split]
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  apply Complex.ext <;>
    simp [linear,anti,Complex.star_def,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im] <;> ring

variable [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (b : X → ℂ) (reg : Continuous (a.defect b))
    (law : ∀ᵐ x ∂μ, ∀ z, a.jacobian x z = a.linear x * (z + b x * star z))
    (nz : ∀ x, a.jacobian x ≠ 0)

include law in
omit [TopologicalSpace X] [μ.IsOpenPosMeasure] in
theorem anti_ae : ∀ᵐ x ∂μ, a.anti x = a.linear x * b x := by
  filter_upwards [law] with x h
  have eq := (a.decompose x 1).symm.trans (h 1)
  rw [star_one,mul_one,mul_one,mul_one,mul_add,mul_one] at eq
  exact add_left_cancel eq

include reg law in
theorem formula (x : X) (z : ℂ) :
    a.jacobian x z = a.linear x * (z + b x * star z) := by
  have zero : a.defect b =ᵐ[μ] (fun _ => (0:ℝ)) := by
    filter_upwards [a.anti_ae μ b law] with y hy
    exact norm_eq_zero.mpr (sub_eq_zero.mpr hy)
  have e := congrFun (Measure.eq_of_ae_eq zero reg continuous_const) x
  rw [a.decompose,sub_eq_zero.mp (norm_eq_zero.mp e),mul_add,mul_assoc]

include reg law nz in
theorem linear_ne (x : X) : a.linear x ≠ 0 := by
  intro zero
  apply nz x
  ext z
  rw [a.formula μ b reg law,zero,zero_mul]
  rfl

def toChange : Change p r b a.logScale where
  forward := a.forward
  backward := a.backward
  jacobian := a.jacobian
  factor := a.linear
  factor_norm x := (Real.exp_log (norm_pos_iff.mpr (a.linear_ne μ b reg law nz x))).symm
  formula := a.formula μ b reg law
  origin := a.origin
  derivative := a.derivative
  push := a.push
  center := a.center
  smooth := a.smooth
  pull := a.pull

#print axioms toChange
end SmoothCharts
end
end Bolza.Quasi.Surface
