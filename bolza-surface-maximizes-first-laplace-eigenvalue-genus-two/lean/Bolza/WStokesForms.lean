import WStokesShift
import WStokesCore

/-! # Test one-forms on the centered atlas

The input transformation law concerns only a weight-one germ. Its
lowering and formal adjoint inherit their tensor laws by differentiation.
The Stokes hypothesis can therefore be used on both products. -/
namespace Bolza.Poincare.Center
open Tube Complex Metric MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

private theorem D_cont {f : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f 0) (k : ℂ) :
    ContDiffAt ℝ 1 (D k f) 0 := by
  have m := hf.fderiv_right (m := 1) (by norm_num)
  exact ((m.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (m.clm_apply contDiffAt_const))).mul contDiffAt_const

private theorem lowered_cont {f : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 1 (lower f) 0 := by
  have g : ContDiffAt ℝ 1 gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  exact ((g.mul g).mul contDiffAt_const).mul (D_cont hf I)

private theorem raised_cont {f : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 1 (adj2 f) 0 := by
  have g : ContDiffAt ℝ 1 gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  have a : ContDiffAt ℝ 1 connection 0 :=
    (contDiffAt_const.mul conjCLE.contDiff.contDiffAt).mul (g.inv (by simp [gap]))
  exact (a.mul (hf.of_le (by norm_num))).sub (D_cont hf (-I))

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {μ : Measure X} (c : Tube.Centered p)

def Tensor (n : ℕ) (f : X → ℂ → ℂ) :=
  ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), f x =ᶠ[𝓝 z] fun w =>
    deriv (transition c x z) w ^ n * f (p x z) (transition c x z w)

theorem section_form {n : ℕ} {f : X → ℂ → ℂ} (s : Stokes c μ)
    (h : Tensor c n f) (r : ∀ x, ContDiffAt ℝ 1 (f x) 0) : (atlas c s).Form n f := by
  refine ⟨r,fun x => ?_⟩
  filter_upwards [h x] with z hz
  have e : transition c x z z = 0 := shift_zero _ _
  simpa only [e] using hz.self_of_nhds

structure Tests (μ : Measure X) where
  tests : Submodule ℝ (Lp ℂ 2 μ)
  chart : tests →ₗ[ℝ] X → ℂ → ℂ
  center : ∀ t : tests, ∀ᵐ x ∂μ, chart t x 0 = 2 * (t : Lp ℂ 2 μ) x
  smooth : ∀ t : tests, ∀ x, ContDiffAt ℝ 2 (chart t x) 0
  compatible : ∀ t : tests, Tensor c 1 (chart t)
  finite_quad : ∀ t : tests, MemLp (fun x => Lowering.raised (chart t x)) 2 μ
  finite_scalar : ∀ t : tests, MemLp (fun x => lower (chart t x) 0) 2 μ

namespace Tests
variable {c} (d : Tests c μ)

theorem transform (t : d.tests) (x : X) : ∀ᶠ z in 𝓝 (0:ℂ),
    lower (d.chart t x) z = lower (d.chart t (p x z)) 0 ∧
    adj2 (d.chart t x) z = deriv (transition c x z) z ^ 2 * adj2 (d.chart t (p x z)) 0 := by
  filter_upwards [d.compatible t x,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z h hz
  exact one_form_transition hz (unit c x hz)
    ((d.smooth t (p x z)).differentiableAt (by norm_num)) (by simpa only [pow_one] using h)

def core (s : Stokes c μ) : (atlas c s).Core where
  tests := d.tests
  chart := d.chart
  center := d.center
  twice := d.smooth
  form t := section_form c s (d.compatible t) fun x => (d.smooth t x).of_le (by norm_num)
  quad t := ⟨fun x => raised_cont (d.smooth t x), fun x => (d.transform t x).mono fun _ h => h.2⟩
  scalar t := by
    refine ⟨fun x => lowered_cont (d.smooth t x),fun x => ?_⟩
    filter_upwards [d.transform t x] with z h
    rw [pow_zero,one_mul]
    exact h.1
  finite_quad := d.finite_quad
  finite_scalar := d.finite_scalar

#print axioms core
end Tests
end
end Bolza.Poincare.Center
