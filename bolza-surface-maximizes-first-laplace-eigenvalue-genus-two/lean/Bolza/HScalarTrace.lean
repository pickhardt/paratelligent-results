import HScalarLocal
import WStokesCenter
import NineteenJetDisk

/-! # The conformal change of the Hessian trace -/
namespace Bolza.Quasi.Surface.PolarDisk
open Filter Topology Lens Metric Complex Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 17000

abbrev H (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ (fderiv ℝ f) z
def tr (f : ℂ → ℝ) (z : ℂ) := H f z 1 1 + H f z I I

theorem scaled_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    B a a + B (I*a) (I*a) = ‖a‖^2 * (B 1 1 + B I I) := by
  have p : a = a.re • (1:ℂ) + a.im • I := by
    simp [Complex.real_smul,Complex.re_add_im]
  have q : I*a = (-a.im) • (1:ℂ) + a.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  rw [Complex.sq_norm,Complex.normSq_apply]
  conv_lhs => rw [q]; lhs; rw [p]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem twice {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    dir v (dir v f) z = H f z v v := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  change fderiv ℝ (fun t => fderiv ℝ f t v) z v = _
  rw [fderiv_clm_apply (d.differentiableAt le_rfl) (differentiableAt_const v)]
  simp [H]

private theorem chain {F : ℂ → ℝ} {Z : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 F (Z z)) (hz : AnalyticAt ℂ Z z) (v : ℂ) :
    dir v (dir v (F ∘ Z)) z =
      fderiv ℝ F (Z z) (v*(v*deriv (deriv Z) z)) +
      H F (Z z) (v*deriv Z z) (v*deriv Z z) := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ F) (Z z) := hf.fderiv_right (by norm_num)
  have h : dir v (F ∘ Z) =ᶠ[𝓝 z] fun x => fderiv ℝ F (Z x) (v*deriv Z x) := by
    filter_upwards [hz.eventually_analyticAt,hz.continuousAt.eventually
      (hf.eventually (by norm_num))] with x a b
    rw [dir,((b.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (a.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
    rfl
  let B := ContinuousLinearMap.mul ℝ ℂ v
  have f := (d.differentiableAt le_rfl).hasFDerivAt.comp z
    (hz.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have g := B.hasFDerivAt.comp z
    (hz.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [(dir_congr v h).eq_of_nhds,dir]
  change fderiv ℝ (fun x => ((fderiv ℝ F) ∘ Z) x ((B ∘ deriv Z) x)) z v = _
  rw [fderiv_clm_apply f.differentiableAt g.differentiableAt,f.fderiv,g.fderiv]
  rfl

private theorem trace_change {f F : ℂ → ℝ} {Z : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 F (Z z)) (hz : AnalyticAt ℂ Z z) (eq : f =ᶠ[𝓝 z] F ∘ Z) :
    ContDiffAt ℝ 2 f z ∧ tr f z = ‖deriv Z z‖^2 * tr F (Z z) := by
  have c : ContDiffAt ℝ 2 f z :=
    (hf.comp z (hz.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq eq
  refine ⟨c,?_⟩
  have e (v : ℂ) : H f z v v = dir v (dir v (F ∘ Z)) z :=
    (twice c v).symm.trans (dir_congr v (dir_congr v eq)).eq_of_nhds
  rw [tr,e,e,chain hf hz,chain hf hz,one_mul,one_mul,one_mul,← mul_assoc I I,I_mul_I,
    neg_one_mul,map_neg,tr,← scaled_trace]
  ring

theorem disk_eq {f g : ℂ → ℝ} (h : DiskEquation f g) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ContDiffAt ℝ 2 f z ∧ tr f z = -(2/(1-‖z‖^2))^2 * g z := by
  obtain ⟨r,F,hr,hF,v,e⟩ := h z hz
  let Z (w : ℂ) := 2 * Tube.shift z r w
  have a : AnalyticAt ℂ (Tube.shift z r) z := by
    exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (Tube.shift_denom hz hz))
  have b : AnalyticAt ℂ Z z := analyticAt_const.mul a
  have zero : Z z = 0 := by simp [Z,Tube.shift_zero]
  have h' : ContDiffAt ℝ 2 F (Z z) := by rw [zero]; exact hF
  obtain ⟨c,k⟩ := trace_change h' b e
  have d : deriv Z z = 2 * (r / gap z) := by
    rw [← deriv_shift hz]
    exact (a.differentiableAt.hasDerivAt.const_mul (2:ℂ)).deriv
  have s : gap z = ((1 - ‖z‖^2 : ℝ) : ℂ) := by
    simp [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have n : 0 < 1-‖z‖^2 := sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) (by simpa [mem_ball] using hz) (by decide))
  have m : -tr F 0 = g z := by
    simpa only [chartJet,twice hF,tr] using v
  refine ⟨c,?_⟩
  rw [k,zero,d,s,norm_mul,norm_div,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_pos n,
    Complex.norm_ofNat,← m]
  ring

#print axioms disk_eq
end
end Bolza.Quasi.Surface.PolarDisk
