import KleinTensors

/-! # The holomorphic lift of the complete horizontal strip

The exponential followed by the Cayley map sends the strip to the disk.
The closing motion of the mirror circuit intertwines translation on the
strip with a deck action. Differentiating gives the multiplier needed
for the pullback of a quadratic differential. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000
open Hurwitz DeckFrame

def cover (z : ℂ) : ℂ := anchor.atZ (cayley (Complex.exp z))

private theorem right_half {z : ℂ} (h : z ∈ StripField.strip) : 0 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h)

private theorem good_den {z : ℂ} (h : z ∈ StripField.strip) : Complex.exp z + 1 ≠ 0 := by
  intro e
  have t := congrArg Complex.re e
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at t
  linarith only [t,right_half h]

private theorem raw_in {z : ℂ} (h : z ∈ StripField.strip) : ‖cayley (Complex.exp z)‖ < 1 := by
  rw [cayley,norm_div]
  apply (div_lt_one (norm_pos_iff.mpr (good_den h))).mpr
  nlinarith only [Strip.gap (Complex.exp z),right_half h,norm_nonneg (Complex.exp z + 1),
    norm_nonneg (Complex.exp z - 1)]

theorem cover_in {z : ℂ} (h : z ∈ StripField.strip) : ‖cover z‖ < 1 :=
  anchor.maps (raw_in h)

theorem cover_diff {z : ℂ} (h : z ∈ StripField.strip) : DifferentiableAt ℂ cover z :=
  (anchor.jac (raw_in h)).differentiableAt.comp z (Strip.raw_deriv (good_den h)).differentiableAt

theorem cover_add {z : ℂ} (h : z ∈ StripField.strip) :
    z + mark 18 ∈ StripField.strip := by
  simpa only [StripField.strip,Set.mem_setOf_eq,Complex.add_im,Complex.ofReal_im,add_zero] using h

theorem cover_wrap {z : ℂ} (h : z ∈ StripField.strip) :
    ∃ k ∈ gamma, cover (z+mark 18) = k.atZ (cover z) ∧
      _root_.deriv cover (z+mark 18) = _root_.deriv k.atZ (cover z) * _root_.deriv cover z := by
  obtain ⟨k,hk,e⟩ := alignment.period
  have eq : (cover ∘ (fun t => t+mark 18)) =ᶠ[𝓝 z] k.atZ ∘ cover := by
    filter_upwards [StripField.opened.mem_nhds h] with t ht
    simp only [Function.comp_apply,cover]
    rw [←k.comp_apply anchor (raw_in ht),←e,Motion.comp_apply _ _ (raw_in ht),
      boost_apply _ _ (raw_in ht) (good_den ht),Complex.exp_add,Complex.ofReal_exp,mul_comm]
  refine ⟨k,hk,eq.self_of_nhds,?_⟩
  have a := (cover_diff (cover_add h)).hasDerivAt.comp z
    ((hasDerivAt_id' z).add_const (mark 18 : ℂ))
  have b := (k.jac (cover_in h)).differentiableAt.hasDerivAt.comp z (cover_diff h).hasDerivAt
  rw [mul_one] at a
  exact a.deriv.symm.trans (eq.deriv_eq.trans b.deriv)

theorem cover_local (p : StripPoint) (hp : |p.2| < 1) :
    tube.F =ᶠ[𝓝 p] cover ∘ flatPoint := by
  filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  change anchor.atZ (W x) = cover (flatPoint x)
  rw [W_cayley,Strip.height_core hx.le]
  rfl

theorem flat_mem {p : StripPoint} (hp : |p.2| < 1) : flatPoint p ∈ StripField.strip := by
  have b : |p.2| < Real.pi / 2 := by linarith only [hp,Real.pi_gt_three]
  simpa [flatPoint,StripField.strip] using abs_lt.mp b

theorem cover_sx (p : StripPoint) (hp : |p.2| < 1) :
    fderiv ℝ tube.F p sx = _root_.deriv cover (flatPoint p) := by
  have l : flatPoint = Strip.argument := by
    funext x
    rw [flatPoint,Strip.argument_apply,mul_comm Complex.I]
  have a := (cover_diff (flat_mem hp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [l] at a
  rw [(cover_local p hp).fderiv_eq,l,(a.comp p Strip.argument.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,show Strip.argument sx = 1 by simp [Strip.argument_apply,sx]]
  change 1 * _root_.deriv cover (Strip.argument p) = _
  rw [one_mul]

open private slope slope_norm from XStripMap

private theorem raw_scale {z : ℂ} (h : z ∈ StripField.strip) :
    ‖2 * Complex.exp z / (Complex.exp z + 1)^2‖ =
      (Real.cos z.im)⁻¹ * factor (cayley (Complex.exp z)) := by
  have f : factor (cayley (Complex.exp z)) =
      2 * (Complex.exp z).re / ‖Complex.exp z + 1‖^2 := by
    have n := norm_ne_zero_iff.mpr (good_den h)
    rw [factor,cayley,norm_div,div_pow]
    field_simp
    rw [Strip.gap]
    ring
  have k : Real.cos z.im ≠ 0 := (Real.cos_pos_of_mem_Ioo h).ne'
  rw [norm_div,norm_mul,norm_pow,f,Complex.exp_re,Complex.norm_exp,show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [← mul_div_assoc]
  congr 1
  field_simp
  rw [mul_assoc]

theorem cover_metric {z : ℂ} (h : z ∈ StripField.strip) :
    ‖_root_.deriv cover z‖ = (Real.cos z.im)⁻¹ * factor (cover z) := by
  have a : HasDerivAt cover (slope anchor (cayley (Complex.exp z)) *
      (2 * Complex.exp z / (Complex.exp z + 1)^2)) z :=
    (anchor.jac (raw_in h)).comp z (Strip.raw_deriv (good_den h))
  rw [a.deriv,norm_mul,slope_norm,raw_scale h,cover,factor,factor,anchor.boundaryScale (raw_in h)]
  ring

theorem cover_scale (p : StripPoint) (hp : |p.2| < 1) :
    ‖_root_.deriv cover (flatPoint p)‖ = (Real.cos p.2)⁻¹ * factor (tube.F p) := by
  rw [cover_metric (flat_mem hp),(cover_local p hp).self_of_nhds,Function.comp_apply,
    show (flatPoint p).im = p.2 by simp [flatPoint]]

#print axioms cover_metric
#print axioms cover_scale
#print axioms cover_wrap
#print axioms cover_sx
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
