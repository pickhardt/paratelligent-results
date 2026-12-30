import PeriodNormPlane
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases

/-! Both monic forms have the same norm. Inversion exchanges the
two radial moments, and the mixed integral vanishes by parity. -/
namespace Bolza.PeriodNorm
open Real MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem second_radial : (∫ r in Ioi (0:ℝ), r^2 * mean r) = S := by
  have image : (fun r : ℝ => r⁻¹) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact mem_Ioi.mpr (inv_pos.2 (mem_Ioi.mp hr))
    · intro hy
      exact ⟨y⁻¹,mem_Ioi.mpr (inv_pos.2 (mem_Ioi.mp hy)),inv_inv _⟩
  have d : ∀ r ∈ Ioi (0:ℝ), HasDerivWithinAt (fun y => y⁻¹) (-(r^2)⁻¹) (Ioi 0) r :=
    fun _ hr => (hasDerivAt_inv (mem_Ioi.mp hr).ne').hasDerivWithinAt
  have inj : InjOn (fun r : ℝ => r⁻¹) (Ioi 0) := inv_injective.injOn
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj mean
  rw [image,mean_integral] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' := mem_Ioi.mp hr
  dsimp
  rw [mean_inv hr',abs_neg,abs_of_nonneg (by positivity)]
  field_simp
  ring

theorem second : (∫ x : ℂ, ‖x‖^2 * reference x) = 2*π*S :=
  plane_weight (fun r => r^2) (by fun_prop) sq_nonneg second_radial

theorem second_integrable : Integrable (fun x : ℂ => ‖x‖^2 * reference x) := by
  apply Integrable.of_integral_ne_zero
  rw [second]
  have h : 0 < S := lt_trans (by norm_num) bounds.1
  positivity

theorem mixed_integrable : Integrable (fun x : ℂ => x * (reference x:ℂ)) := by
  have t := reference_integrable.add second_integrable
  have m : Measurable reference := by unfold reference; fun_prop
  refine t.mono' ((measurable_id.mul (Complex.measurable_ofReal.comp m)).aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  have b : 0 ≤ reference x := by unfold reference; positivity
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg b]
  dsimp
  have h : ‖x‖ ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h b

theorem mixed : (∫ x : ℂ, x * (reference x:ℂ)) = 0 := by
  have e (x : ℂ) : -x * (reference (-x):ℂ) = -(x * (reference x:ℂ)) := by
    unfold reference
    rw [show (-x)^5 - -x = -(x^5-x) by ring,norm_neg,neg_mul]
  rw [← self_eq_neg ℝ ℂ,← integral_neg]
  simp_rw [← e]
  have t := Measure.integral_comp_smul volume (fun x : ℂ => x * (reference x:ℂ)) (-1)
  simpa only [neg_one_smul,abs_inv,abs_pow,abs_neg,abs_one,one_pow,inv_one,one_smul] using t.symm

def gram (i j : Fin 2) :=
  (∫ x : ℂ, x^i.val * conj (x^j.val) * (reference x:ℂ))/((2*π:ℝ):ℂ)

theorem gram_eq (i j : Fin 2) : gram i j = if i=j then (S:ℂ) else 0 := by
  have nn : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have zero : (∫ x : ℂ, conj x * (reference x:ℂ)) = 0 := by
    have h := congrArg (fun z : ℂ => conj z) mixed
    simpa only [← integral_conj,map_mul,Complex.conj_ofReal,map_zero] using h
  have diag (x : ℂ) : x * conj x * (reference x:ℂ) = ((‖x‖^2 * reference x : ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  have cancelS : (↑(2*π*S:ℝ):ℂ) / ((2*π:ℝ):ℂ) = ↑S := by
    rw [Complex.ofReal_mul,mul_div_cancel_left₀ _ nn]
  fin_cases i <;> fin_cases j
  · change (∫ x : ℂ, x^0 * conj (x^0) * (reference x:ℂ))/((2*π:ℝ):ℂ) =
      if (0:Fin 2)=0 then (S:ℂ) else 0
    simp only [pow_zero,map_one,one_mul,integral_complex_ofReal,plane,if_true]
    exact cancelS
  · change (∫ x : ℂ, x^0 * conj (x^1) * (reference x:ℂ))/((2*π:ℝ):ℂ) =
      if (0:Fin 2)=1 then (S:ℂ) else 0
    simp only [pow_zero,pow_one,one_mul,zero,zero_div,if_neg (show (0:Fin 2) ≠ 1 by decide)]
  · change (∫ x : ℂ, x^1 * conj (x^0) * (reference x:ℂ))/((2*π:ℝ):ℂ) =
      if (1:Fin 2)=0 then (S:ℂ) else 0
    simp only [pow_zero,pow_one,map_one,mul_one,mixed,zero_div,if_neg (show (1:Fin 2) ≠ 0 by decide)]
  · change (∫ x : ℂ, x^1 * conj (x^1) * (reference x:ℂ))/((2*π:ℝ):ℂ) =
      if (1:Fin 2)=1 then (S:ℂ) else 0
    simp only [pow_one,diag,integral_complex_ofReal,second,if_true]
    exact cancelS

#print axioms second
#print axioms mixed_integrable
#print axioms gram_eq
end
end Bolza.PeriodNorm
