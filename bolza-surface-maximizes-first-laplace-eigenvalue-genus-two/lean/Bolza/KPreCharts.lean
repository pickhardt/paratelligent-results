import KDisk

/-! # The forward equation before constructing an inverse

The absolute value of the Beltrami defect is continuous in the surface
point, since the chart phases drop out. The equation therefore holds at
every center, and recentering gives the equation on each disk germ. The
forward chart is locally injective by its projection to the original disk.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Poincare Curv Filter Topology ChartNorm
open Complex (I)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

variable {X : Type}

structure ForwardCharts (p r : X → ℂ → X) where
  forward : X → ℂ → ℂ
  jacobian : X → ℂ →L[ℝ] ℂ
  origin : ∀ x, forward x 0 = 0
  smooth : ∀ x, ContDiffAt ℝ 3 (forward x) 0
  derivative : ∀ x, HasFDerivAt (forward x) (jacobian x) 0
  push : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), r x (forward x z) = p x z

namespace ForwardCharts

variable {p r : X → ℂ → X} (a : ForwardCharts p r)

theorem decompose (x : X) (z : ℂ) :
    a.jacobian x z = ChartNorm.principal (a.jacobian x) * z + conjugate (a.jacobian x) * star z := by
  have split : z.re • (1:ℂ) + z.im • I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [← split]
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  apply Complex.ext <;>
    simp [ChartNorm.principal,conjugate,Complex.star_def,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im] <;> ring

def defect (b : X → ℂ) (x : X) :=
  ‖conjugate (a.jacobian x) - ChartNorm.principal (a.jacobian x) * b x‖

variable [TopologicalSpace X] (c : Tube.Centered p) (d : Tube.Centered r)

include c in
theorem forward_inj (x : X) : ∃ s ∈ 𝓝 (0:ℂ), Set.InjOn (a.forward x) s := by
  obtain ⟨v,hv,h⟩ := c.op x
  refine ⟨v.source ∩ {z | r x (a.forward x z) = p x z},
    inter_mem (v.open_source.mem_nhds hv) (a.push x), ?_⟩
  intro z hz w hw eq
  apply v.injOn hz.1 hw.1
  rw [h]
  exact hz.2.symm.trans ((congrArg (r x) eq).trans hw.2)

include d in
theorem defect_continuous {b : X → ℂ} (reg : FrameRegular c b) :
    Continuous (a.defect b) := by
  apply c.continuous_from_center
  intro x
  have v : ContinuousAt (fun z => rad z / rad (a.forward x z)) 0 :=
    (continuousAt_const.sub (continuousAt_id.norm.pow 2)).div
      (continuousAt_const.sub ((a.smooth x).continuousAt.norm.pow 2)) (by simp [a.origin,rad])
  have t : ContDiffAt ℝ 2 (fderiv ℝ (a.forward x)) 0 :=
    (a.smooth x).fderiv_right (by norm_num)
  have e (w : ℂ) : ContinuousAt (fun z => fderiv ℝ (a.forward x) z w) 0 :=
    (t.clm_apply (contDiffAt_const (c:=w))).continuousAt
  have l : ContinuousAt (fun z => ChartNorm.principal (fderiv ℝ (a.forward x) z)) 0 :=
    ((e 1).sub (continuousAt_const.mul (e I))).div_const 2
  have m : ContinuousAt (fun z => conjugate (fderiv ℝ (a.forward x) z)) 0 :=
    ((e 1).add (continuousAt_const.mul (e I))).div_const 2
  apply (v.mul (m.sub (l.mul (reg x).2.continuousAt)).norm).congr
  filter_upwards [norm_germs c d a.forward a.jacobian a.origin a.smooth
    a.derivative a.push a.decompose x b] with z hz
  exact hz.2.symm

variable [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {b : X → ℂ}
    (reg : FrameRegular c b)
    (law : ∀ᵐ x ∂μ, ∀ z, a.jacobian x z = ChartNorm.principal (a.jacobian x) * (z + b x * star z))

include d μ reg law

theorem at_center (x : X) :
    conjugate (a.jacobian x) = ChartNorm.principal (a.jacobian x) * b x := by
  have zero : a.defect b =ᵐ[μ] (fun _ => (0:ℝ)) := by
    filter_upwards [law] with y h
    have eq := (a.decompose y 1).symm.trans (h 1)
    rw [star_one,mul_one,mul_one,mul_one,mul_add,mul_one] at eq
    exact norm_eq_zero.mpr (sub_eq_zero.mpr (add_left_cancel eq))
  have e := congrFun (Measure.eq_of_ae_eq zero
    (a.defect_continuous c d reg) continuous_const) x
  exact sub_eq_zero.mp (norm_eq_zero.mp e)

theorem beltrami (x : X) :
    D I (a.forward x) =ᶠ[𝓝 0] fun z => D (-I) (a.forward x) z * localCoefficient c b x z := by
  have e := norm_germs c d a.forward a.jacobian a.origin a.smooth
    a.derivative a.push a.decompose x b
  have t : Tendsto (a.forward x) (𝓝 0) (𝓝 0) := by
    simpa only [a.origin] using (a.smooth x).continuousAt.tendsto
  filter_upwards [e,rad_near,t.eventually rad_near] with z hz hz₁ hz₂
  have eq := hz.2
  rw [a.at_center c d μ reg law,sub_self,norm_zero] at eq
  rw [z_principal,bar_conjugate]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
    (div_pos hz₁ hz₂).ne'))

#print axioms forward_inj
#print axioms beltrami
end ForwardCharts
end
end Bolza.Quasi.Surface
