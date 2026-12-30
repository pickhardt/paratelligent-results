import GChartCocycle
import GChartDerivative

/-! # Intrinsic norms of marked derivatives

Pass from unit tangent coordinates to the original Poincaré disks.
In the recentered differential the two frame phases have unit norm.
For the anti-linear part the extra phase is precisely the weight
of the Beltrami coefficient. The remaining ratio of radial factors
is smooth, so the intrinsic defect is continuous and the logarithm
of the nonvanishing principal norm is twice differentiable.
-/
namespace Bolza.Quasi.Surface.SmoothCharts
open Filter Topology ChartNorm
open Complex (I)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

variable {X : Type} {p r : X → ℂ → X} (a : SmoothCharts p r)

private def twice : ℂ →L[ℝ] ℂ := (2:ℝ) • ContinuousLinearMap.id ℝ ℂ
private def half : ℂ →L[ℝ] ℂ := (2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℂ

def disk (x : X) : ℂ → ℂ := half ∘ a.forward x ∘ twice

theorem disk_zero (x : X) : a.disk x 0 = 0 := by
  simp only [disk,Function.comp_apply,map_zero,a.origin]

theorem disk_smooth (x : X) : ContDiffAt ℝ 3 (a.disk x) 0 := by
  have h : ContDiffAt ℝ 3 (a.forward x) (twice 0) := by
    rw [map_zero]
    exact a.forward_smooth _
  exact half.contDiff.contDiffAt.comp 0 (h.comp 0 twice.contDiff.contDiffAt)

theorem disk_deriv (x : X) : HasFDerivAt (a.disk x) (a.jacobian x) 0 := by
  have h : HasFDerivAt (a.forward x) (a.jacobian x) (twice 0) := by
    rw [map_zero]
    exact a.derivative x
  have t := half.hasFDerivAt.comp 0 (h.comp 0 twice.hasFDerivAt)
  have e : half.comp ((a.jacobian x).comp twice) = a.jacobian x := by
    ext z
    change (2:ℝ)⁻¹ • a.jacobian x ((2:ℝ) • z) = _
    rw [map_smul,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [e] at t
  exact t

theorem disk_push (x : X) : ∀ᶠ z in 𝓝 (0:ℂ), r x (a.disk x z) = p x z := by
  have t : Tendsto twice (𝓝 0) (𝓝 0) := by simpa using twice.continuous.tendsto 0
  filter_upwards [t.eventually (a.push x)] with z h
  have H (w : ℂ) : half w = w / 2 := by
    change (2:ℝ)⁻¹ • w = _
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,mul_comm,div_eq_mul_inv]
  have T : twice z / 2 = z := by
    change ((2:ℝ) • z) / 2 = _
    rw [Complex.real_smul,Complex.ofReal_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  simpa only [disk,Function.comp_apply,H,Tube.scaled,T] using h

variable [TopologicalSpace X] (c : Tube.Centered p) (d : Tube.Centered r)

omit [TopologicalSpace X] in
private theorem ratio (x : X) :
    ContDiffAt ℝ 2 (fun z => rad z / rad (a.disk x z)) 0 := by
  have h : ContDiffAt ℝ 2 (a.disk x) 0 := (a.disk_smooth x).of_le (by
    rw [show (3:WithTop ℕ∞) = 2+1 by norm_num]
    exact le_self_add)
  exact (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).div
    (contDiffAt_const.sub (h.norm_sq ℝ)) (by simp [disk_zero,rad])

omit [TopologicalSpace X] in
private theorem components (x : X) :
    ContDiffAt ℝ 2 (fun z => principal (fderiv ℝ (a.disk x) z)) 0 ∧
    ContDiffAt ℝ 2 (fun z => conjugate (fderiv ℝ (a.disk x) z)) 0 := by
  have t : ContDiffAt ℝ 2 (fderiv ℝ (a.disk x)) 0 :=
    (a.disk_smooth x).fderiv_right (by norm_num)
  have e (w : ℂ) : ContDiffAt ℝ 2 (fun z => fderiv ℝ (a.disk x) z w) 0 :=
    t.clm_apply contDiffAt_const
  exact ⟨((e 1).sub (contDiffAt_const.mul (e I))).div_const 2,
    ((e 1).add (contDiffAt_const.mul (e I))).div_const 2⟩

include d in
theorem defect_continuous {b : X → ℂ}
    (form : Weight.AnalyticSection p (Poincare.Center.square c) b) : Continuous (a.defect b) := by
  apply c.continuous_from_center
  intro x
  have hol := (analytic_codazzi c form x).2.1
  obtain ⟨l,m⟩ := a.components x
  apply ((a.ratio x).continuousAt.mul (m.sub (l.mul hol)).continuousAt.norm).congr
  filter_upwards [norm_germs c d a.disk a.jacobian a.disk_zero a.disk_smooth
    a.disk_deriv a.disk_push a.decompose x b] with z hz
  exact hz.2.symm

include c d in
theorem logScale_smooth (hn : ∀ y, a.linear y ≠ 0) : C2 p a.logScale := by
  intro x
  have n : principal (fderiv ℝ (a.disk x) 0) ≠ 0 := by
    rw [(a.disk_deriv x).fderiv]
    exact hn _
  have l := (a.ratio x).mul ((a.components x).1.norm ℝ n)
  have s := l.log (by simp [rad,disk_zero,n])
  have k : ContDiffAt ℝ 2 (fun z => a.logScale (p x z)) 0 := by
    apply s.congr_of_eventuallyEq
    filter_upwards [norm_germs c d a.disk a.jacobian a.disk_zero a.disk_smooth
      a.disk_deriv a.disk_push a.decompose x (fun _ => 0)] with z hz
    exact congrArg Real.log hz.1
  have e : ContDiffAt ℝ 2 (fun z => a.logScale (p x z)) ((0:ℂ)/2) := by simpa using k
  have h : ContDiffAt ℝ 2 (fun z : ℂ => z / 2) 0 := contDiffAt_id.div_const (2:ℂ)
  have t := e.comp (f:=fun z : ℂ => z / 2) 0 h
  exact t

#print axioms defect_continuous
#print axioms logScale_smooth
end
end Bolza.Quasi.Surface.SmoothCharts
