import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Fourier coefficients of a periodic holomorphic function
A function that is holomorphic in the strip |Im z| < π/2 and has real period
L satisfies Parseval's identity on every horizontal line. Its coefficients
are fixed multiples of exponentials, by Cauchy's theorem on a rectangle. -/
namespace Klein.Strip.Holomorphic
open MeasureTheory Complex Set
open scoped Interval
noncomputable section
set_option Elab.async false

/-- The strip covered by a full collar in its flat coordinate. -/
def band : Set ℂ := {z | |z.im| < Real.pi/2}

structure Periodic (L : ℝ) (Q : ℂ → ℂ) : Prop where
  pos : 0 < L
  hol : DifferentiableOn ℂ Q band
  period : ∀ z ∈ band, Q (z+L) = Q z

variable {L : ℝ} {Q : ℂ → ℂ} (h : Periodic L Q)

def wave (L : ℝ) (k : ℤ) (z : ℂ) : ℂ := exp (-(2*Real.pi*I*k/L)*z)

/-- Coefficient on the line of height y, normalized by 1/√L. -/
def coeff (L : ℝ) (Q : ℂ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  (1/√L : ℝ) • ∫ s in (0:ℝ)..L, wave L k s * Q (s+y*I)

theorem line_mem {y : ℝ} (hy : |y| < Real.pi/2) (s : ℝ) : (s+y*I : ℂ) ∈ band := by
  simpa [band] using hy

include h in
theorem line_continuous {y : ℝ} (hy : |y| < Real.pi/2) :
    Continuous (fun s : ℝ => Q (s+y*I)) :=
  h.hol.continuousOn.comp_continuous (by fun_prop) (line_mem hy)

include h in
/-- Cauchy's theorem: the integral of Q against a holomorphic character
does not depend on the height. -/
theorem level (k : ℤ) {y : ℝ} (hy : |y| < Real.pi/2) :
    (∫ s in (0:ℝ)..L, wave L k (s+y*I) * Q (s+y*I)) = ∫ s in (0:ℝ)..L, wave L k s * Q s := by
  have L0 : (L:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have sub : ([[(0:ℂ).re,((L:ℂ)+y*I).re]] ×ℂ [[(0:ℂ).im,((L:ℂ)+y*I).im]]) ⊆ band := by
    intro z hz
    have hz : z.im ∈ [[(0:ℝ),y]] := by simpa using hz.2
    have := abs_sub_left_of_mem_uIcc hz
    simp only [sub_zero] at this
    exact this.trans_lt hy
  have r := integral_boundary_rect_eq_zero_of_differentiableOn (fun z => wave L k z * Q z)
    0 ((L:ℂ)+y*I) (by
      apply DifferentiableOn.mul
      · unfold wave; fun_prop
      · exact h.hol.mono sub)
  have side : (∫ t in (0:ℝ)..y, wave L k (L+t*I) * Q (L+t*I)) =
      ∫ t in (0:ℝ)..y, wave L k (0+t*I) * Q (0+t*I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have m : ((0:ℝ)+t*I : ℂ) ∈ band := by
      apply line_mem
      have := abs_sub_left_of_mem_uIcc ht
      simp only [sub_zero] at this
      exact this.trans_lt hy
    have p := h.period _ m
    have w : wave L k (L+t*I) = wave L k (0+t*I) := by
      unfold wave
      rw [show -(2*Real.pi*I*k/L)*((L:ℂ)+t*I) =
        -(2*Real.pi*I*k/L)*(0+t*I) + (-k:ℤ)*(2*Real.pi*I) by push_cast; field_simp; ring,
        exp_add,exp_int_mul_two_pi_mul_I,mul_one]
    change wave L k (L+t*I) * Q (L+t*I) = wave L k (0+t*I) * Q (0+t*I)
    rw [w]
    congr 1
    rw [show (L:ℂ)+t*I = (0:ℝ)+t*I+L by push_cast; ring,p]
    simp
  simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,
    zero_re,zero_im,add_im,mul_im,zero_add,ofReal_zero,zero_mul] at r side
  rw [side,add_sub_cancel_right] at r
  exact (sub_eq_zero.mp r).symm

include h in
theorem coeff_eq (k : ℤ) {y : ℝ} (hy : |y| < Real.pi/2) :
    coeff L Q k y = Real.exp (-(2*Real.pi*k/L)*y) • coeff L Q k 0 := by
  have s : ∀ s : ℝ, wave L k s * Q (s+y*I) =
      (Real.exp (-(2*Real.pi*k/L)*y):ℂ) * (wave L k (s+y*I) * Q (s+y*I)) := by
    intro s
    have : wave L k s = (Real.exp (-(2*Real.pi*k/L)*y):ℂ) * wave L k (s+y*I) := by
      unfold wave
      rw [ofReal_exp,←exp_add]
      congr 1
      push_cast
      linear_combination (2*Real.pi*k/L*y:ℂ)*I_sq
    rw [this,mul_assoc]
  unfold coeff
  simp only [s,ofReal_zero,zero_mul,add_zero]
  rw [intervalIntegral.integral_const_mul,level h k hy,smul_comm,real_smul (x:=Real.exp _)]

include h in
/-- Parseval's identity on a horizontal line. -/
theorem parseval {y : ℝ} (hy : |y| < Real.pi/2) :
    HasSum (fun k => ‖coeff L Q k y‖^2) (∫ s in (0:ℝ)..L, ‖Q (s+y*I)‖^2) := by
  haveI : Fact (0 < L) := ⟨h.pos⟩
  have per : Function.Periodic (fun s : ℝ => Q (s+y*I)) L := by
    intro s
    have := h.period _ (line_mem hy s)
    simpa [add_right_comm] using this
  let f : C(AddCircle L,ℂ) := ⟨per.lift,continuous_coinduced_dom.mpr (line_continuous h hy)⟩
  let F := ContinuousMap.toLp (E:=ℂ) 2 (AddCircle.haarAddCircle (T:=L)) ℂ f
  have cf (k : ℤ) : fourierCoeff F k = ((1/L : ℝ):ℂ) * ∫ s in (0:ℝ)..L, wave L k s * Q (s+y*I) := by
    rw [fourierCoeff_toLp,fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,real_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change fourier (-k) (s:AddCircle L) * Q (s+y*I) = wave L k s * Q (s+y*I)
    rw [fourier_coe_apply]
    unfold wave
    congr 2; push_cast; ring
  have sq : √L^2 = L := Real.sq_sqrt h.pos.le
  have sp : 0 < √L := Real.sqrt_pos.mpr h.pos
  have cc (k : ℤ) : ‖coeff L Q k y‖^2 = L*‖fourierCoeff F k‖^2 := by
    rw [cf,coeff,norm_smul,norm_mul,mul_pow,mul_pow,norm_real,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by have := h.pos; positivity),div_pow,div_pow,sq]
    have := h.pos.ne'
    field_simp; ring
  have total : (∫ t, ‖F t‖^2 ∂AddCircle.haarAddCircle (T:=L)) = (1/L)*∫ s in (0:ℝ)..L, ‖Q (s+y*I)‖^2 := by
    have e : (∫ t, ‖F t‖^2 ∂AddCircle.haarAddCircle (T:=L)) = ∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle (T:=L) := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (AddCircle.haarAddCircle (T:=L)) (𝕜:=ℂ) (p:=2) f] with t ht
      rw [show F t = f t from ht]
    have v : (∫ t : AddCircle L, ‖f t‖^2) = L*∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle (T:=L) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
        ENNReal.toReal_ofReal h.pos.le,smul_eq_mul]
    have i := AddCircle.intervalIntegral_preimage L 0 (fun t => ‖f t‖^2)
    rw [zero_add,v] at i
    rw [e,show (∫ s in (0:ℝ)..L, ‖Q (s+y*I)‖^2) = ∫ s in (0:ℝ)..L, ‖f (s:AddCircle L)‖^2 from rfl,i]
    field_simp [h.pos.ne']
  have summ : Summable (fun k => ‖fourierCoeff F k‖^2) := by
    have := lp.memℓp (fourierBasis.repr F)
    have := this.summable (by norm_num)
    simpa [fourierBasis_repr] using this
  have t := summ.hasSum
  rw [tsum_sq_fourierCoeff,total] at t
  have t' := t.mul_left L
  rw [←mul_assoc,mul_one_div_cancel h.pos.ne',one_mul] at t'
  simpa only [cc] using t'

/-- The height in the flat coordinate at signed distance r. -/
def height (r : ℝ) := Real.arctan (Real.sinh r)
theorem height_lt (r : ℝ) : |height r| < Real.pi/2 :=
  abs_lt.mpr ⟨by simpa [neg_div] using Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩

theorem height_deriv (r : ℝ) : HasDerivAt height (1/Real.cosh r) r := by
  convert (Real.hasDerivAt_sinh r).arctan using 1
  rw [show 1+Real.sinh r^2 = Real.cosh r^2 from (Real.cosh_sq' r).symm]
  field_simp [(Real.cosh_pos r).ne']; ring

include h in
theorem coeff_deriv (k : ℤ) (r : ℝ) :
    HasDerivAt (fun r => coeff L Q k (height r))
      ((-(2*Real.pi*k/L)/Real.cosh r) • coeff L Q k (height r)) r := by
  have e : (fun r => coeff L Q k (height r)) =
      fun r => Real.exp (-(2*Real.pi*k/L)*height r) • coeff L Q k 0 :=
    funext fun r => coeff_eq h k (height_lt r)
  rw [e,coeff_eq h k (height_lt r)]
  convert (((height_deriv r).const_mul (-(2*Real.pi*k/L))).exp).smul_const (coeff L Q k 0) using 1
  rw [smul_smul]; congr 1; ring

theorem coeff_mean (y : ℝ) : coeff L Q 0 y = (1/√L : ℝ) • ∫ s in (0:ℝ)..L, Q (s+y*I) := by
  simp [coeff,wave]

#print axioms parseval
#print axioms coeff_deriv
end
end Klein.Strip.Holomorphic
