import GAreaJac
import GChartNorm
import GAreaLocal

/-! # The area law on two marked disk atlases

Recentring multiplies the real Jacobian by the ratio of the two
Poincaré densities. The phases have norm one and drop out. The
resulting function is continuous even with measurable frame choices. -/
namespace Bolza.Quasi.Surface
open Metric Filter Topology MeasureTheory Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000

private theorem det_mul (α : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ α) = ‖α‖^2 := by
  rw [← planarDet_eq_det]
  have h := det_scale α id
  rw [show planarDet id = 1 by simp [planarDet],one_mul] at h
  exact h

private theorem density_rotation (z α : ℂ) (u : ‖α‖ = 1) :
    Disk.den z = ‖α / gap z‖^2 / Real.pi := by
  have e : gap z = ((1 - ‖z‖^2 : ℝ) : ℂ) := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  rw [Disk.den,norm_div,u,e,Complex.norm_real,Real.norm_eq_abs,div_pow,one_pow,sq_abs]
  rw [div_div, mul_comm Real.pi]

private theorem density_transform (z w α β : ℂ) (u : ‖α‖ = 1) (v : ‖β‖ = 1)
    (M N : ℂ →L[ℝ] ℂ) (h : ∀ x, β / gap w * M x = N (α / gap z * x)) :
    Disk.den z * |planarDet N| = |M.det| * Disk.den w := by
  have e : (LinearMap.mulLeft ℝ (β / gap w)).comp M.toLinearMap =
      N.toLinearMap.comp (LinearMap.mulLeft ℝ (α / gap z)) := LinearMap.ext h
  have k := congrArg (fun f : ℂ →ₗ[ℝ] ℂ => |LinearMap.det f|) e
  simp only [LinearMap.det_comp,abs_mul,det_mul,abs_of_nonneg (sq_nonneg (_:ℝ))] at k
  rw [density_rotation z α u,density_rotation w β v,
    show planarDet N = _ from planarDet_eq_det N.toLinearMap]
  change _ = |LinearMap.det M.toLinearMap| * _
  rw [div_mul_eq_mul_div,mul_comm _ |LinearMap.det _|,← k,← mul_div_assoc,mul_comm _ |LinearMap.det _|]


namespace SmoothCharts
variable {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (a : SmoothCharts p r) (c : Tube.Centered p) (d : Tube.Centered r)

include c d in
private theorem local_density (x : X) : ∀ᶠ z in 𝓝 (0:ℂ),
    Disk.den z * |planarDet (a.jacobian (p x z))| =
      |(fderiv ℝ (a.disk x) z).det| * Disk.den (a.disk x z) := by
  filter_upwards [ChartNorm.tangent c d a.disk a.jacobian a.disk_zero a.disk_smooth
    a.disk_deriv a.disk_push x] with z h
  exact density_transform z _ _ _ (unit c x h.1) (unit d x h.2.1) _ _ h.2.2

include c d in
theorem area_continuous : Continuous (fun x => |planarDet (a.jacobian x)|) := by
  apply c.continuous_from_center
  intro x
  have den : ContinuousAt Disk.den 0 :=
    Disk.den_cont.continuousAt (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1))
  have dens : ContinuousAt Disk.den (a.disk x 0) := by rw [a.disk_zero]; exact den
  have smooth : ContDiffAt ℝ 2 (fderiv ℝ (a.disk x)) 0 :=
    (a.disk_smooth x).fderiv_right (by norm_num)
  have test (w : ℂ) : ContinuousAt (fun z => fderiv ℝ (a.disk x) z w) 0 :=
    (smooth.clm_apply contDiffAt_const).continuousAt
  have det : ContinuousAt (fun z => planarDet (fderiv ℝ (a.disk x) z)) 0 := by
    unfold planarDet
    have re (w : ℂ) := Complex.continuous_re.continuousAt.comp (test w)
    have im (w : ℂ) := Complex.continuous_im.continuousAt.comp (test w)
    exact ((re 1).mul (im Complex.I)).sub ((im 1).mul (re Complex.I))
  have nz : Disk.den 0 ≠ 0 := by simp [Disk.den,Real.pi_ne_zero]
  apply ((det.abs.mul (dens.comp (a.disk_smooth x).continuousAt)).div den nz).congr
  filter_upwards [a.local_density c d x,den.eventually_ne nz] with z eq ne
  symm
  change |planarDet (a.jacobian (p x z))| =
    |planarDet (fderiv ℝ (a.disk x) z)| * Disk.den (a.disk x z) / Disk.den z
  rw [eq_div_iff ne,mul_comm,eq]
  exact congrArg (fun t : ℝ => |t| * Disk.den (a.disk x z))
    (planarDet_eq_det (fderiv ℝ (a.disk x) z).toLinearMap).symm

include d in
theorem jacobian_unique {b : X → ℂ} {u : X → ℝ} (m : Change p r b u) (x : X) :
    m.jacobian x = a.jacobian x := by
  obtain ⟨v,hv,h⟩ := d.op x
  have t : Tendsto (fun z : ℂ => z / 2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z / 2) by fun_prop).tendsto 0
  have ft : Tendsto (m.forward x) (𝓝 0) (𝓝 0) := by
    simpa only [m.origin] using (m.derivative x).continuousAt.tendsto
  have gt : Tendsto (a.forward x) (𝓝 0) (𝓝 0) := by
    simpa only [a.origin] using (a.derivative x).continuousAt.tendsto
  apply (m.derivative x).unique
  apply (a.derivative x).congr_of_eventuallyEq
  have n := v.open_source.mem_nhds hv
  filter_upwards [m.push x,a.push x,(t.comp ft).eventually n,
    (t.comp gt).eventually n] with z u w mem mem'
  have eq : v (m.forward x z / 2) = v (a.forward x z / 2) := by
    rw [h]
    exact u.trans w.symm
  exact (div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp (v.injOn mem mem' eq)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {ν σ : Measure X}

include a c d in
theorem area_law (src : ∀ x, Disk.Chart ν (p x)) (tgt : ∀ x, Disk.Chart σ (r x))
    {b : X → ℂ} {u : X → ℝ} (m : Change p r b u) :
    (area ν).withDensity (fun x => ENNReal.ofReal |planarDet (m.jacobian x)|) =
      ENNReal.ofReal (4*Real.pi) • σ := by
  simp_rw [a.jacobian_unique d m]
  rw [area,withDensity_smul_measure]
  refine congrArg (_ • ·) (chart_density c src tgt a.disk (a.area_continuous c d).measurable ?_)
  intro x
  have h := (a.disk_smooth x).eventually (by norm_num)
  filter_upwards [a.local_density c d x,a.disk_push x,h,
    ((a.disk_smooth x).continuousAt.eventually
      (ball_mem_nhds (a.disk x 0) (by norm_num : (0:ℝ) < 1)))] with z e k r s
  rw [a.disk_zero] at s
  exact ⟨s,k,r.differentiableAt (by norm_num),e⟩

#print axioms area_law
end SmoothCharts
end
end Bolza.Quasi.Surface
