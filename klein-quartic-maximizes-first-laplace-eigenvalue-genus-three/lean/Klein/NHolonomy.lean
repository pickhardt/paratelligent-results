import Mathlib

/-! # The axis of a hyperbolic matrix
A real matrix of determinant one whose trace exceeds two in absolute value is
a dilation in a suitable coordinate of the upper half-plane. -/
namespace Klein.Holonomy
open Complex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- The coordinate (p z + q)/(r z + s), in which the matrix a b c d dilates. -/
structure Axis (a b c d : ℝ) where
  (p q r s l : ℝ)
  pos : 0 < p*s-q*r
  big : 1 < |l|
  trace : a+d = l+l⁻¹
  up : p*a+q*c = l*p ∧ p*b+q*d = l*q
  down : r*a+s*c = l⁻¹*r ∧ r*b+s*d = l⁻¹*s

theorem eigenvalue {t : ℝ} (h : 2 < |t|) : ∃ l : ℝ, 1 < |l| ∧ t = l+l⁻¹ := by
  have g : 0 < t^2-4 := by nlinarith [sq_abs t,abs_nonneg t]
  have s := Real.sq_sqrt g.le
  have n := Real.sqrt_nonneg (t^2-4)
  set w := √(t^2-4)
  rcases lt_or_ge 0 t with k|k
  · rw [abs_of_pos k] at h
    have b : 1 < (t+w)/2 := by linarith
    refine ⟨(t+w)/2,b.trans_le (le_abs_self _),?_⟩
    have z : (t+w)/2 ≠ 0 := by linarith
    field_simp; nlinarith
  · rw [abs_of_nonpos k] at h
    have b : (t-w)/2 < -1 := by linarith
    refine ⟨(t-w)/2,by rw [abs_of_neg (by linarith)]; linarith,?_⟩
    have z : (t-w)/2 ≠ 0 := by linarith
    have z' : t-w ≠ 0 := by linarith
    field_simp; nlinarith

/-- Reverse the sign of one row if the orientation is wrong. -/
theorem oriented {a b c d l p q r s : ℝ} (ne : p*s-q*r ≠ 0) (big : 1 < |l|) (tr : a+d = l+l⁻¹)
    (up : p*a+q*c = l*p ∧ p*b+q*d = l*q) (down : r*a+s*c = l⁻¹*r ∧ r*b+s*d = l⁻¹*s) :
    Nonempty (Axis a b c d) := by
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨⟨-p,-q,r,s,l,by linarith,big,tr,⟨?_,?_⟩,down⟩⟩
    · linear_combination -up.1
    · linear_combination -up.2
  · exact ⟨⟨p,q,r,s,l,h,big,tr,up,down⟩⟩

theorem axis {a b c d : ℝ} (det : a*d-b*c = 1) (hyp : 2 < |a+d|) : Nonempty (Axis a b c d) := by
  obtain ⟨l,big,tr⟩ := eigenvalue hyp
  have z : l ≠ 0 := by rintro rfl; norm_num at big
  have i : l*l⁻¹ = 1 := mul_inv_cancel₀ z
  have ne : l-l⁻¹ ≠ 0 := by
    intro e
    have k : l*l = 1 := by linear_combination i+l*e
    have m : abs l*abs l = 1 := by rw [←abs_mul,k,abs_one]
    nlinarith only [m,big]
  by_cases hc : c = 0
  · subst hc
    have f : (l-a)*(l-d) = 0 := by linear_combination -l*tr+det-i
    have m : a-d ≠ 0 := by
      intro e
      rcases mul_eq_zero.mp f with g|g
      · exact ne (by linear_combination 2*g+tr+e)
      · exact ne (by linear_combination 2*g+tr-e)
    rcases mul_eq_zero.mp f with g|g
    · have hl : l⁻¹ = d := by linear_combination -g-tr
      refine oriented (p := a-d) (q := b) (r := 0) (s := 1) (by simpa using m) big tr ⟨?_,?_⟩ ⟨?_,?_⟩
      · linear_combination -(a-d)*g
      · linear_combination -b*g
      · simp
      · rw [hl]; ring
    · have hl : l⁻¹ = a := by linear_combination -g-tr
      refine oriented (p := 0) (q := 1) (r := a-d) (s := b) (fun e => m (by linear_combination -e)) big tr
        ⟨?_,?_⟩ ⟨?_,?_⟩
      · simp
      · linear_combination -g
      · rw [hl]; ring
      · rw [hl]; ring
  · refine oriented (p := c) (q := l-a) (r := c) (s := l⁻¹-a) (fun e => ?_) big tr ⟨?_,?_⟩ ⟨?_,?_⟩
    · exact mul_ne_zero hc ne (by linear_combination -e)
    · ring
    · linear_combination l*tr-det+i
    · ring
    · linear_combination l⁻¹*tr-det+i

namespace Axis
variable {a b c d : ℝ} (x : Axis a b c d)

def coord (z : ℂ) : ℂ := (x.p*z+x.q)/(x.r*z+x.s)

theorem den_ne {z : ℂ} (h : 0 < z.im) : (x.r*z+x.s : ℂ) ≠ 0 := by
  intro e
  have i := congrArg Complex.im e
  have r := congrArg Complex.re e
  simp at i r
  rcases i with i|i
  · rw [i] at r; simp at r
    have := x.pos; rw [i,r] at this; simp at this
  · exact h.ne' i

theorem coord_im (z : ℂ) :
    (x.coord z).im = (x.p*x.s-x.q*x.r)*z.im/normSq (x.r*z+x.s) := by
  rw [coord,Complex.div_im]
  rw [←sub_div]
  congr 1
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem coord_pos {z : ℂ} (h : 0 < z.im) : 0 < (x.coord z).im := by
  rw [x.coord_im]
  exact div_pos (mul_pos x.pos h) (normSq_pos.mpr (x.den_ne h))

/-- In the new coordinate the matrix acts by the factor l². -/
theorem dilate {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : w*(c*z+d) = a*z+b) : x.coord w = (x.l^2 : ℝ)*x.coord z := by
  have l0 : x.l ≠ 0 := by intro e; have := x.big; rw [e] at this; norm_num at this
  have u : (x.p*(a*z+b)+x.q*(c*z+d) : ℂ) = x.l*(x.p*z+x.q) := by
    have u1 := congrArg (fun t : ℝ => (t:ℂ)) x.up.1
    have u2 := congrArg (fun t : ℝ => (t:ℂ)) x.up.2
    push_cast at u1 u2; linear_combination z*u1+u2
  have v : x.l*(x.r*(a*z+b)+x.s*(c*z+d) : ℂ) = (x.r*z+x.s) := by
    have v1 := congrArg (fun t : ℝ => (t:ℂ)) x.down.1
    have v2 := congrArg (fun t : ℝ => (t:ℂ)) x.down.2
    have li : (x.l:ℂ)*(x.l:ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast l0)
    push_cast at v1 v2; linear_combination x.l*z*v1+x.l*v2+(x.r*z+x.s)*li
  have e : (c*z+d : ℂ) ≠ 0 := by
    intro k
    rw [k,mul_zero] at h
    rw [k,←h,mul_zero,mul_zero,add_zero,mul_zero] at v
    exact x.den_ne hz v.symm
  rw [coord,coord,←mul_div_assoc,div_eq_div_iff (x.den_ne hw) (x.den_ne hz)]
  apply mul_right_cancel₀ e
  rw [←h] at u v
  rw [Complex.ofReal_pow]
  linear_combination (x.r*z+x.s)*u-x.l*(x.p*z+x.q)*v

/-- Derivative of the new coordinate along a path. -/
theorem coord_deriv {w : ℝ → ℂ} {w' : ℂ} {s : ℝ} (h : HasDerivAt w w' s) (p : 0 < (w s).im) :
    HasDerivAt (fun s => x.coord (w s)) (((x.p*x.s-x.q*x.r : ℝ):ℂ)*w'/(x.r*w s+x.s)^2) s := by
  have n := ((h.const_mul (x.p:ℂ)).add_const (x.q:ℂ)).div ((h.const_mul (x.r:ℂ)).add_const (x.s:ℂ)) (x.den_ne p)
  convert n using 1
  congr 1; push_cast; ring

/-- It is an isometry of the hyperbolic metric. -/
theorem speed {z w : ℂ} (h : 0 < z.im) :
    ‖((x.p*x.s-x.q*x.r : ℝ):ℂ)*w/(x.r*z+x.s)^2‖/(x.coord z).im = ‖w‖/z.im := by
  have n := (normSq_pos.mpr (x.den_ne h)).ne'
  have m := norm_ne_zero_iff.mpr (x.den_ne h)
  rw [x.coord_im,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos x.pos,norm_pow,
    normSq_eq_norm_sq]
  have k := x.pos.ne'
  field_simp; ring

/-- The translation length. -/
def length : ℝ := 2*Real.log |x.l|
theorem length_pos : 0 < x.length := mul_pos two_pos (Real.log_pos x.big)
theorem exp_length : Real.exp x.length = x.l^2 := by
  rw [length,two_mul,Real.exp_add,Real.exp_log (one_pos.trans x.big),←sq,sq_abs]
theorem cosh_length : 2*Real.cosh (x.length/2) = |a+d| := by
  have p := one_pos.trans x.big
  rw [length,show 2*Real.log |x.l|/2 = Real.log |x.l| by ring,Real.cosh_eq,Real.exp_neg,Real.exp_log p,x.trace]
  rcases abs_cases x.l with ⟨e,h⟩|⟨e,h⟩
  · rw [e] at p ⊢; rw [abs_of_pos (by positivity)]; ring
  · have q : x.l⁻¹ < 0 := inv_lt_zero.mpr h
    rw [e,abs_of_neg (by linarith),inv_neg]; ring
end Axis

#print axioms axis
#print axioms Axis.dilate
end
end Klein.Holonomy
