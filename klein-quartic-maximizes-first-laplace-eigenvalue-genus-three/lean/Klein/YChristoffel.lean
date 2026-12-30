import YCancel

/-! # The mixed Christoffel symbol at the center of a disk chart

Differentiate the metric identity along both coordinate axes.
At the center the disk factor is stationary, so the two derivatives
recover the two real components of the mixed second derivative.
The result is unchanged for an orientation-reversing chart. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000

private theorem metric_projection {v u : ℝ → ℂ} {k : ℝ → ℝ} {t r : ℝ} {a b : ℂ}
    (vd : HasDerivAt v a t) (ud : HasDerivAt u b t) (u0 : u t = 0)
    (d : HasDerivAt k r t) (c : k t ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, ‖v x‖ = (k x)⁻¹ * factor (u x)) :
    k t * ⟪v t,a⟫ = -r * ‖v t‖^2 := by
  have f : HasDerivAt (fun x => factor (u x)) 0 t := by
    simpa [factor,u0] using ((ud.norm_sq.const_sub 1).div_const 2)
  have e : (fun x => ‖v x‖^2 * (k x)^2) =ᶠ[𝓝 t] (fun x => factor (u x)^2) := by
    filter_upwards [d.continuousAt.eventually_ne c,h] with y hy h'
    rw [←mul_pow,h',mul_comm,←mul_assoc,mul_inv_cancel₀ hy,one_mul]
  have j := (vd.norm_sq.mul (d.pow 2)).unique ((f.pow 2).congr_of_eventuallyEq e)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) c)
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero] at j
  linear_combination j

private theorem mixed_vector {v q m e : ℂ} {t : ℝ} (n : v ≠ 0)
    (a : ⟪v,q⟫ = 0) (b : ⟪v,m⟫ = t * ‖v‖^2)
    (c : m = e * q) (s : e = Complex.I ∨ e = -Complex.I) :
    m = t • v := by
  rw [real_inner_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex,RCLike.inner_apply] at a b
  have l : (m * conj v).im = 0 := by
    rw [c,mul_assoc]
    rcases s with rfl|rfl <;> simp [a]
  apply mul_right_cancel₀ (show conj v ≠ 0 by simpa using n)
  rw [smul_mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ext
  · rw [b,Complex.smul_re,Complex.ofReal_re,smul_eq_mul]
  · rw [l,Complex.smul_im,Complex.ofReal_im,smul_zero]

open private x_line y_line from XPullback

theorem center_mixed {φ : StripPoint → ℂ} {p : StripPoint}
    (hp : p ∈ rect) (d : ContDiffAt ℝ 2 φ p) (zero : φ p = 0) (e : ℂ)
    (cr : ∀ᶠ t in 𝓝 p, fderiv ℝ φ t sy = e * fderiv ℝ φ t sx)
    (he : e = Complex.I ∨ e = -Complex.I)
    (scale : ∀ᶠ t in 𝓝 p, ‖fderiv ℝ φ t sx‖ = (Real.cos t.2)⁻¹ * factor (φ t)) :
    secondAt φ p sx sy = Real.tan p.2 • (fderiv ℝ φ p sx) := by
  let v := fderiv ℝ φ p sx
  have co := cos_pos_rect hp
  have n : v ≠ 0 := by
    apply norm_pos_iff.mp
    unfold v
    rw [scale.self_of_nhds,zero,factor,norm_zero]
    positivity
  have x := x_line p.1 p.2
  have y := y_line p.1 p.2
  have k := (d.differentiableAt (by norm_num)).hasFDerivAt
  have a := metric_projection (axis_derivative d sx x rfl) (k.comp_hasDerivAt p.1 x) zero
    (hasDerivAt_const p.1 (Real.cos p.2)) co.ne'
    (x.continuousAt.eventually scale)
  have b := metric_projection (axis_derivative d sx y rfl) (k.comp_hasDerivAt p.2 y) zero
    (Real.hasDerivAt_cos p.2) co.ne' (y.continuousAt.eventually scale)
  have z : secondAt φ p sx sy = e * secondAt φ p sx sx := by
    have r : (fun t => fderiv ℝ φ (t,p.2) sy) =ᶠ[𝓝 p.1]
        (fun t => e * fderiv ℝ φ (t,p.2) sx) := x.continuousAt.eventually cr
    exact (axis_derivative d sy x rfl).unique
      (((axis_derivative d sx x rfl).const_mul e).congr_of_eventuallyEq r)
  refine mixed_vector n ?_ ?_ z he
  · rw [neg_zero,zero_mul] at a
    exact (mul_eq_zero.mp a).resolve_left co.ne'
  · rw [second_symm d sy sx,neg_neg] at b
    rw [Real.tan_eq_sin_div_cos,div_mul_eq_mul_div,eq_div_iff co.ne',mul_comm]
    exact b

#print axioms center_mixed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
