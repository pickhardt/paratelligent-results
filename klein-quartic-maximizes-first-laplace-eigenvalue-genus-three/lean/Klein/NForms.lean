import NSection
import YField

/-! # The six quadratic differentials on the quartic
An orthonormal frame of quadratic differentials on the 336 chambers is
transferred here to the half-plane and to the surface. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

/-- The Cayley map to the disk. -/
def cay (w : ℂ) : ℂ := (w-Complex.I)/(w+Complex.I)

theorem cay_den {w : ℂ} (h : 0 < w.im) : w+Complex.I ≠ 0 := by
  intro a
  have b := congrArg Complex.im a
  simp at b; linarith

theorem cay_gap {w : ℂ} (h : 0 < w.im) : 1-‖cay w‖^2 = 4*w.im/‖w+Complex.I‖^2 := by
  have n := norm_pos_iff.mpr (cay_den h)
  rw [cay,norm_div,div_pow,eq_div_iff (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  simp only [Complex.sq_norm,Complex.normSq_apply]; simp; ring

theorem cay_in {w : ℂ} (h : 0 < w.im) : ‖cay w‖ < 1 := by
  have g := cay_gap h
  have n := norm_pos_iff.mpr (cay_den h)
  have p : 0 < 4*w.im/‖w+Complex.I‖^2 := by positivity
  nlinarith [norm_nonneg (cay w)]

theorem cay_deriv {w : ℂ} (h : 0 < w.im) : HasDerivAt cay (2*Complex.I/(w+Complex.I)^2) w := by
  have t := hasDerivAt_id' w
  have d := (t.sub_const Complex.I).div (t.add_const Complex.I) (cay_den h)
  convert d using 1
  congr 1; ring

theorem cay_upper {z : ℂ} (h : ‖z‖ < 1) : cay (upperPoint z) = z := by
  have n := upper_den_ne h
  have k := cay_den (upper_pos h)
  rw [cay,div_eq_iff k,upperPoint]
  field_simp; ring

theorem upper_cay {w : ℂ} (h : 0 < w.im) : upperPoint (cay w) = w := by
  obtain ⟨z,hz,rfl⟩ := KSV.onto h
  rw [cay_upper hz]

variable (u : UpperUniformization)

/-- A quadratic differential in the half-plane, normalized for the hyperbolic norm. -/
def form (c : Fin 6 → ℂ) (w : ℂ) : ℂ := 4*(2*Complex.I/(w+Complex.I)^2)^2*quadratic u c (cay w)

theorem form_hol (c : Fin 6 → ℂ) : DifferentiableOn ℂ (form u c) {w | 0 < w.im} := by
  intro w hw
  have a : DifferentiableAt ℂ (quadratic u c) (cay w) :=
    (quadratic_hol u c).differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using cay_in hw))
  have b := a.comp w (cay_deriv hw).differentiableAt
  have d : DifferentiableAt ℂ (fun w : ℂ => 4*(2*Complex.I/(w+Complex.I)^2)^2) w := by
    have n : (w+Complex.I)^2 ≠ 0 := pow_ne_zero 2 (cay_den hw)
    fun_prop (disch := assumption)
  exact (d.mul b).differentiableWithinAt

def size (c : Fin 6 → ℂ) (z : ℍ) : ℝ := ‖form u c z‖*z.im^2

theorem size_disk (c : Fin 6 → ℂ) (z : ℍ) :
    size u c z = (1-‖cay z‖^2)^2*‖quadratic u c (cay z)‖ := by
  rw [cay_gap z.im_pos,size,form,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,Complex.norm_I]
  have n := norm_pos_iff.mpr (cay_den z.im_pos)
  simp only [Complex.norm_ofNat]
  change _*z.im^2 = (4*z.im/_)^2*_
  field_simp; ring

theorem frac_pos (B : SL(2,ℝ)) {w : ℂ} (h : 0 < w.im) : 0 < (realFrac B.val w).im := by
  let z : ℍ := ⟨w,h⟩
  have t : 0 < ((B • z : ℍ) : ℂ).im := (B • z).im_pos
  rwa [act_frac] at t

/-- The transformation law under the deck group. -/
theorem form_deck (c : Fin 6 → ℂ) {g : SL(2,ℝ)} (h : g ∈ signed) {w : ℂ} (hw : 0 < w.im) :
    form u c (realFrac g.val w)*(1/((g.val 1 0 : ℝ)*w+(g.val 1 1 : ℝ))^2)^2 = form u c w := by
  have key {m : SL(2,ℝ)} (hm : m ∈ principal) :
      form u c (realFrac m.val w)*(1/((m.val 1 0 : ℝ)*w+(m.val 1 1 : ℝ))^2)^2 = form u c w := by
    obtain ⟨q,n,e⟩ := (KSV.exact_level m.val).mp hm
    obtain ⟨f,hf⟩ := q.principal.represented Hurwitz.split_place n
    have hg : f ∈ Hurwitz.gamma := ⟨q,hf⟩
    have pos (v : ℂ) (hv : 0 < v.im) : 0 < (realFrac m.val v).im := frac_pos m hv
    have eq (v : ℂ) (hv : 0 < v.im) : cay (realFrac m.val v) = f.atZ (cay v) := by
      have a := upper_act q n (cay_in hv)
      rw [upper_cay hv] at a
      rw [show realFrac m.val v = realAct q v by rw [realAct,e],←a,cay_upper (q.principal.maps n (cay_in hv)),
        q.principal.eval hf]
    have d1 := (cay_deriv (pos w hw)).comp w (frac_deriv m hw)
    have d2 := (f.jac (cay_in hw)).differentiableAt.hasDerivAt.comp w (cay_deriv hw)
    have d := (d1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw) (fun v hv => (eq v hv).symm))).unique d2
    have t := quadratic_deck u c hg (cay_in hw)
    rw [form,form,←t,eq w hw]
    linear_combination 4*quadratic u c (f.atZ (cay w))*
      (2*Complex.I/(realFrac m.val w+Complex.I)^2*(1/((m.val 1 0 : ℝ)*w+(m.val 1 1 : ℝ))^2)+
        _root_.deriv f.atZ (cay w)*(2*Complex.I/(w+Complex.I)^2))*d
  rcases h with h|h
  · exact key h
  · have k := key h
    have e : realFrac (-g).val w = realFrac g.val w := by
      simp only [realFrac,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Complex.ofReal_neg]
      rw [neg_mul,neg_mul,←neg_add,←neg_add,neg_div_neg_eq]
    rw [e] at k
    rw [←k]
    congr 3
    simp only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Complex.ofReal_neg]
    ring

/-- The pullback of the differential by an isometry. -/
def pulled (B : SL(2,ℝ)) (c : Fin 6 → ℂ) (w : ℂ) : ℂ :=
  form u c (realFrac B.val w)*(1/((B.val 1 0 : ℝ)*w+(B.val 1 1 : ℝ))^2)^2

theorem pulled_hol (B : SL(2,ℝ)) (c : Fin 6 → ℂ) : DifferentiableOn ℂ (pulled u B c) {w | 0 < w.im} := by
  intro w hw
  have a : DifferentiableAt ℂ (form u c) (realFrac B.val w) :=
    (form_hol u c).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (frac_pos B hw))
  have b := a.comp w (frac_deriv B hw).differentiableAt
  have d : DifferentiableAt ℂ (fun w : ℂ => (1/((B.val 1 0 : ℝ)*w+(B.val 1 1 : ℝ))^2)^2 : ℂ → ℂ) w := by
    have n : (((B.val 1 0 : ℝ):ℂ)*w+(B.val 1 1 : ℝ))^2 ≠ 0 := pow_ne_zero 2 (frac_den B hw)
    fun_prop (disch := assumption)
  exact (b.mul d).differentiableWithinAt

theorem pulled_size (B : SL(2,ℝ)) (c : Fin 6 → ℂ) (z : ℍ) :
    ‖pulled u B c z‖*z.im^2 = size u c (B • z) := by
  have n := norm_pos_iff.mpr (frac_den B z.im_pos)
  have i : (B • z).im = z.im/‖((B.val 1 0 : ℝ):ℂ)*z+(B.val 1 1 : ℝ)‖^2 := by
    change ((B • z : ℍ) : ℂ).im = _; rw [act_frac,frac_im]; rfl
  rw [size,i,act_frac,pulled,norm_mul,norm_pow,norm_div,norm_one,norm_pow]
  field_simp

theorem frac_mul (A B : SL(2,ℝ)) (z : ℍ) : realFrac (A*B).val z = realFrac A.val (realFrac B.val z) := by
  rw [←act_frac,mul_smul,act_frac,act_frac]

/-- Pulling back along a deck transformation in the coordinate B. -/
theorem pulled_deck (B : SL(2,ℝ)) (c : Fin 6 → ℂ) {g : SL(2,ℝ)} (h : g ∈ deck B) (z : ℍ) :
    pulled u B c (realFrac g.val z)*(1/((g.val 1 0 : ℝ)*(z:ℂ)+(g.val 1 1 : ℝ))^2)^2 = pulled u B c z := by
  have chain (A C : SL(2,ℝ)) (w : ℍ) : 1/(((A*C).val 1 0 : ℝ)*(w:ℂ)+((A*C).val 1 1 : ℝ))^2 =
      1/((A.val 1 0 : ℝ)*(realFrac C.val w)+(A.val 1 1 : ℝ))^2*(1/((C.val 1 0 : ℝ)*(w:ℂ)+(C.val 1 1 : ℝ))^2) := by
    have n := frac_den C w.im_pos
    have e : (((A*C).val 1 0 : ℝ):ℂ)*(w:ℂ)+((A*C).val 1 1 : ℝ) =
        ((A.val 1 0 : ℝ)*(realFrac C.val w)+(A.val 1 1 : ℝ))*((C.val 1 0 : ℝ)*(w:ℂ)+(C.val 1 1 : ℝ)) := by
      rw [add_mul,mul_assoc,realFrac,div_mul_cancel₀ _ n]
      change (((A.val*C.val) 1 0 : ℝ):ℂ)*(w:ℂ)+((A.val*C.val) 1 1 : ℝ) = _
      simp only [Matrix.mul_apply,Fin.sum_univ_two]; push_cast; ring
    rw [e,mul_pow,one_div_mul_one_div]
  have k := form_deck u c h (B • z).im_pos
  have w1 : ((B • z : ℍ) : ℂ) = realFrac B.val z := act_frac B z
  change form u c (realFrac (B*g*B⁻¹).val ((B • z : ℍ):ℂ))*_ = _ at k
  have e1 : realFrac (B*g*B⁻¹).val ((B • z : ℍ):ℂ) = realFrac B.val (realFrac g.val z) := by
    rw [←act_frac,←mul_smul,inv_mul_cancel_right,act_frac,frac_mul]
  have e2 := chain (B*g*B⁻¹) B z
  rw [inv_mul_cancel_right,chain B g z] at e2
  rw [pulled,pulled]
  change form u c (realFrac (B*g*B⁻¹).val ((B • z : ℍ):ℂ))*
    (1/(((B*g*B⁻¹).val 1 0 : ℝ)*((B • z : ℍ):ℂ)+((B*g*B⁻¹).val 1 1 : ℝ))^2)^2 = _ at k
  rw [e1] at k
  rw [w1] at k
  rw [mul_assoc,←mul_pow,e2,mul_pow,←mul_assoc,k]

theorem size_deck (c : Fin 6 → ℂ) {z w : ℍ} (e : coverMap u z = coverMap u w) : size u c z = size u c w := by
  obtain ⟨m,hm,k⟩ := (u.exact_periods z.im_pos w.im_pos).mp e
  rw [KSV.same] at hm
  let g : SL(2,ℝ) := ⟨m,hm.1⟩
  have gz : g • z = w := UpperHalfPlane.ext ((act_frac g z).trans k)
  rw [←gz,←pulled_size,pulled,form_deck u c (Or.inl hm : g ∈ signed) z.im_pos]
  rfl

theorem form_sum (C : Fin 6 → Fin 6 → ℂ) (x : SixVector) (w : ℂ) :
    ∑ j, form u (C j) w*x j = form u (fun i => ∑ j, x j*C j i) w := by
  simp only [form,quadratic,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms pulled_deck
#print axioms size_deck
end
end Klein.Core.Cylinder
