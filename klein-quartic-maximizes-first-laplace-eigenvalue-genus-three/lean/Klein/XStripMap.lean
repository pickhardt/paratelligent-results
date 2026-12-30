import XStripCore

/-! # The conformal metric of the strip

The Cayley transform turns the exponential coordinate into the disk
coordinate with line element |dz| / cos y. Postcomposition with a disk
motion preserves this identity and the Cauchy–Riemann equations. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Hurwitz DeckFrame Strip

private theorem near_core {x : StripPoint} (h : |x.2| < 1) :
    ∀ᶠ t in 𝓝 x, |t.2| < 1 :=
  continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)

theorem W_deriv {x : StripPoint} (h : |x.2| < 1) (v : StripPoint) :
    fderiv ℝ W x v = argument v * (2 * E x / (E x + 1)^2) := by
  have eq : W =ᶠ[𝓝 x] raw ∘ argument := (near_core h).mono fun _ t => W_core t.le
  have a : E x = Complex.exp (argument x) := by rw [E,height_core h.le]
  have n := E_ne x
  rw [a] at n
  rw [eq.fderiv_eq,a]
  exact DFunLike.congr_fun
    (((raw_deriv n).hasFDerivAt.restrictScalars ℝ).comp x argument.hasFDerivAt).fderiv v

theorem W_cr (x : StripPoint) (h : x ∈ rect) :
    ∀ᶠ t in 𝓝 x, fderiv ℝ W t sy = Complex.I * fderiv ℝ W t sx := by
  filter_upwards [near_core (Strip.core h)] with t ht
  rw [W_deriv ht,W_deriv ht]
  simp [argument_apply,sx,sy]

private theorem factor_W (x : StripPoint) :
    factor (W x) = 2 * (E x).re / ‖E x + 1‖^2 := by
  have hn := norm_ne_zero_iff.mpr (E_ne x)
  rw [factor,W,norm_div,div_pow]
  field_simp
  rw [Strip.gap]
  ring

theorem W_metric (x : StripPoint) (h : x ∈ rect) :
    ‖fderiv ℝ W x sx‖ = (Real.cos x.2)⁻¹ * factor (W x) := by
  have a := Strip.core h
  have k : Real.cos x.2 ≠ 0 := (Real.cos_pos_of_mem_Ioo
    (show x.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      obtain ⟨l,r⟩ := abs_lt.mp a
      constructor <;> linarith only [l,r,Real.pi_gt_three])).ne'
  have m : (E x).re = ‖E x‖ * Real.cos x.2 := by
    rw [E,height_core a.le,Complex.exp_re,Complex.norm_exp]
    simp [argument_apply]
  have s : argument sx = 1 := by simp [argument_apply,sx]
  rw [W_deriv a,s,one_mul,norm_div,norm_mul,norm_pow,factor_W,m,
    show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [← mul_div_assoc]
  congr 1
  field_simp
  rw [mul_assoc]

def stripMap (d : Motion) := d.atZ ∘ W

theorem strip_inside (d : Motion) (x : StripPoint) : ‖stripMap d x‖ < 1 :=
  d.maps (W_inside x)

theorem strip_smooth (d : Motion) : ContDiff ℝ 2 (stripMap d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h : ContDiffAt ℂ 2 d.atZ (W x) := by
    unfold Motion.atZ
    apply ContDiffAt.div
    · exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))
    · exact d.den_ne (W_inside x)
  exact (h.restrict_scalars ℝ).comp x W_smooth.contDiffAt

private def slope (d : Motion) (z : ℂ) :=
  d.phase * (1-(‖d.origin‖^2:ℝ)) / d.den z ^ 2

private theorem slope_norm (d : Motion) (z : ℂ) : ‖slope d z‖ = d.scaleAt z := by
  rw [slope,Motion.scaleAt,norm_div,norm_mul,norm_pow,d.unit,one_mul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.gap]

private theorem strip_deriv (d : Motion) (x v : StripPoint) :
    fderiv ℝ (stripMap d) x v = fderiv ℝ W x v * slope d (W x) :=
  DFunLike.congr_fun (((d.jac (W_inside x)).hasFDerivAt.restrictScalars ℝ).comp x
    (W_smooth.differentiable (by norm_num) x).hasFDerivAt).fderiv v

theorem strip_cr (d : Motion) (x : StripPoint) (h : x ∈ rect) :
    ∀ᶠ t in 𝓝 x, fderiv ℝ (stripMap d) t sy = Complex.I * fderiv ℝ (stripMap d) t sx := by
  filter_upwards [W_cr x h] with t ht
  rw [strip_deriv,strip_deriv,ht,mul_assoc]

theorem strip_metric (d : Motion) (x : StripPoint) (h : x ∈ rect) :
    ‖fderiv ℝ (stripMap d) x sx‖ = (Real.cos x.2)⁻¹ * factor (stripMap d x) := by
  rw [strip_deriv,norm_mul,W_metric x h,slope_norm,stripMap,Function.comp_apply,factor,factor,
    d.boundaryScale (W_inside x)]
  ring

def stripTube (d : Motion)
    (wrap : ∀ r ∈ Set.Icc 0 width, ∀ᶠ t in 𝓝 ((0,r) : StripPoint),
      Related gamma (stripMap d (t.1 + mark 18,t.2)) (stripMap d t))
    (axis : ∀ n < 18, ∃ k ∈ gamma, ∀ y ∈ Atlas.interval,
      k.atZ (stripMap d (station n y,0)) = pathLift n y) : Tube where
  F := stripMap d
  inside := strip_inside d
  smooth := strip_smooth d
  cr := strip_cr d
  metric := strip_metric d
  wrap := wrap
  axis := axis

#print axioms W_deriv
#print axioms W_metric
#print axioms stripTube
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
