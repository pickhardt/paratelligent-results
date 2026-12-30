import UTriangleDef

/-! A point in the first quadrant in its nearest radial position
relative to the third mirror lies in the closed reference triangle. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000



theorem trace_limits : 1.79 ≤ t eta ∧ t eta ≤ 1.81 := by
  obtain ⟨_,_,be,_,_,_⟩ := bounds eta_spec.1 eta_spec.2
  unfold t
  constructor <;> nlinarith only [be.1,be.2]

theorem radial_limits : 0 < Real.sqrt (t eta^2-3) ∧ Real.sqrt (t eta^2-3) ≤ 0.6 := by
  obtain ⟨lo,hi⟩ := trace_limits
  have h : 0 < t eta^2-3 := by nlinarith only [lo]
  exact ⟨Real.sqrt_pos.mpr h,by nlinarith only [lo,hi,Real.sq_sqrt h.le]⟩

theorem circle (z : ℂ) :
    4*(‖j0.lowerRow (-conj z)‖^2-1) = Real.sqrt (t eta^2-3) *
      (Real.sqrt (t eta^2-3)*(1+‖z‖^2)-2*(z.re+t eta*z.im)) := by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,lowerRow,alpha,beta,axis,trace,j0,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
  linear_combination -Real.sq_sqrt (sub_nonneg.mpr eta_split)

theorem denominator {z : ℂ} (hz : ‖z‖ < 1) (h : ‖z‖ ≤ ‖side z‖) :
    1 ≤ ‖j0.lowerRow (-conj z)‖^2 := by
  have e := j0.norm_relation j0_unit (-conj z)
  have u : ‖-conj z‖ < 1 := by simpa using hz
  have d : ‖j0.lowerRow (-conj z)‖ * ‖side z‖ = ‖j0.upper (-conj z)‖ := by
    rw [←norm_mul,side,act,mul_div_cancel₀ _ (j0.inside_den j0_unit u)]
  rw [←d,mul_pow,norm_neg,Complex.norm_conj] at e
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (sq_nonneg ‖j0.lowerRow (-conj z)‖)
  apply le_of_mul_le_mul_right _ (show 0 < 1 - ‖z‖^2 by nlinarith only [hz,norm_nonneg z])
  linarith only [e,k]

theorem in_region {z : ℂ} (hz : ‖z‖<1) (hx : 0≤z.re) (hy : 0≤z.im)
    (h : ‖z‖ ≤ ‖side z‖) : z ∈ region := by
  refine ⟨hz,hx,hy,sub_nonneg.mp ?_⟩
  have b : 0 ≤ 4*(‖j0.lowerRow (-conj z)‖^2-1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (denominator hz h))
  rw [circle] at b
  exact nonneg_of_mul_nonneg_right b radial_limits.1

theorem region_small {z : ℂ} (h : z ∈ region) : ‖z‖ ≤ 0.753 := by
  obtain ⟨hz,hx,hy,h⟩ := h
  have a : ‖z‖ ≤ z.re + z.im := by
    have sq : ‖z‖^2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq,hx,hy,mul_nonneg hx hy]
  have b : z.re + z.im ≤ z.re + t eta*z.im :=
    add_le_add le_rfl (le_mul_of_one_le_left hy (by linarith only [trace_limits.1]))
  have c : 1+‖z‖^2 ≤ 2 := by nlinarith only [hz,norm_nonneg z]
  have e := mul_le_mul radial_limits.2 c (by positivity) (by norm_num)
  linarith only [a,b,h,e]

#print axioms in_region
#print axioms region_small
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

