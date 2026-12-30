import WPole

/-! In the orthonormal frame ((1-|z|²)/2) (1,i), the components
of the gradient of cosh distance to w have a rational formula.
The denominator stays positive on every closed triangle. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

namespace Radial

def den (z : ℂ) : ℝ := 1-(z.re^2+z.im^2)
def top (z : ℂ) : ℝ := 2 * (c - a*z.re - b*z.im)
def potential (z : ℂ) : ℝ := top z / den z - c
def X (z : ℂ) : ℝ := z.re*(potential z + c) - a
def Y (z : ℂ) : ℝ := z.im*(potential z + c) - b

theorem norm_identity (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem den_eq (z : ℂ) : den z = 1-‖z‖^2 := by rw [den,norm_identity]

theorem den_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < den z := by
  rw [den_eq]; nlinarith only [norm_nonneg z,h]

theorem top_eq {z : ℂ} (h : ‖z‖ < 1) : den z * (potential z + c) = top z := by
  rw [potential,sub_add_cancel,mul_div_cancel₀ _ (den_pos h).ne']

theorem potential_eq {z : ℂ} (h : ‖z‖ < 1) : potential z = cosh (radius z) := by
  rw [radius,cosh_two_mul,cosh_sq,sinh_arsinh,sq_sqrt (ratio_nonneg h)]
  rw [ratio,norm_w,norm_identity (z-w),Complex.sub_re,Complex.sub_im,←den_eq,potential]
  have d := (den_pos h).ne'
  have e : (1:ℝ) - 13/1250 ≠ 0 := by norm_num
  field_simp
  unfold den top w a b c
  simp only
  ring

theorem length_sq {z : ℂ} (h : ‖z‖ < 1) : X z ^ 2 + Y z ^ 2 = sinh (radius z) ^ 2 := by
  rw [X,Y,sinh_sq,←potential_eq h]
  have e := top_eq h
  unfold den top at e
  have k : c^2-a^2-b^2=1 := by norm_num [a,b,c]
  linear_combination -(potential z+c)*e - k

theorem radial_length (p : Faces) : X p.2.val ^ 2 + Y p.2.val ^ 2 = sinh (pole.r p) ^ 2 :=
  length_sq p.2.property.1

theorem potential_cont : Continuous (fun p : Faces => potential p.2.val) := by
  have e : (fun p : Faces => potential p.2.val) = fun p => cosh (pole.r p) :=
    funext fun p => potential_eq p.2.property.1
  rw [e]
  exact continuous_cosh.comp pole_continuous

theorem X_cont : Continuous (fun p : Faces => X p.2.val) := by
  exact ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).mul
    (potential_cont.add continuous_const)).sub continuous_const

theorem Y_cont : Continuous (fun p : Faces => Y p.2.val) := by
  exact ((Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)).mul
    (potential_cont.add continuous_const)).sub continuous_const

#print axioms potential_eq
#print axioms radial_length
#print axioms X_cont
#print axioms Y_cont
end Radial
end
end Klein.Stability.Tiles.Triangulation.Standard
