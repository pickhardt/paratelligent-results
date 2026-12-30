import SeventeenDeck
import Mathlib.Tactic.LinearCombination

/-! # A disk shift acts by a positive dilation in half-plane coordinates

Write the displacement of the origin as b = η r with r real and positive.
For the Cayley transform based at i with phase η the shift by b undoes
the dilation by (1+r)/(1−r). Its translation length is therefore attained
at the origin of the disk. -/
namespace Bolza.Tube
open Real Metric Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

private theorem pure_cross {η b : ℂ} {r ℓ : ℝ}
    (he : ‖η‖ = 1) (hb : b = η * (r : ℂ)) (hl : exp ℓ * (1-r) = 1+r)
    (z : ℂ) (hz : 0 < z.im) :
    cayley Complex.I η ((exp ℓ : ℂ)*z) - b =
      cayley Complex.I η z * (1 - star b * cayley Complex.I η ((exp ℓ : ℂ)*z)) := by
  have hi : 0 < Complex.I.im := by simp
  have hv : 0 < ((exp ℓ : ℂ)*z).im := by
    rw [← Complex.real_smul,Complex.smul_im,smul_eq_mul]
    exact mul_pos (exp_pos _) hz
  have hη : star η * η = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,he,
      one_pow,Complex.ofReal_one]
  have scale : (exp ℓ : ℂ) * (1 - (r:ℂ)) = 1 + (r:ℂ) := by exact_mod_cast hl
  have dz := cayley_denom hi hz
  have dv := cayley_denom hi hv
  rw [hb,star_mul,cayley,cayley,mul_assoc _ (star η) (η * _),
    ← mul_assoc (star η) η _, hη, one_mul]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add] at dz dv ⊢
  simp only [Complex.ofReal_exp] at dv scale ⊢
  field_simp
  linear_combination 2 * η * Complex.I * z * (Complex.exp ↑ℓ * z + Complex.I) * scale

theorem pure_translation {X : Type} {p : ℂ → X} {b : ℂ} (hb : b ∈ Metric.ball (0:ℂ) 1)
    (hn : b ≠ 0)
    (deck : ∀ z ∈ Metric.ball (0:ℂ) 1, p ((z-b)/(1-star b*z)) = p z) :
    ∃ ℓ : ℝ, Nonempty (Translation p ℓ) ∧ Bolza.PeriodDisk.coshDist 0 b = Real.cosh ℓ := by
  let r := ‖b‖
  have h : 0 < r := norm_pos_iff.mpr hn
  have k : r < 1 := by simpa only [mem_ball,dist_zero_right] using hb
  have den : 0 < 1-r := sub_pos.mpr k
  let ℓ := log ((1+r)/(1-r))
  have pos : 0 < ℓ := Real.log_pos ((one_lt_div den).mpr (by linarith only [h]))
  have hl : exp ℓ * (1-r) = 1+r := by
    rw [show ℓ = log ((1+r)/(1-r)) from rfl,Real.exp_log (by positivity),
      div_mul_cancel₀ _ den.ne']
  let η : ℂ := b / (r:ℂ)
  have he : ‖η‖ = 1 := by
    rw [show η = b / (r:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos h]
    exact div_self h.ne'
  have eq : b = η * (r:ℂ) := (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')).symm
  have hi : 0 < Complex.I.im := by simp
  have cross := pure_cross he eq hl
  refine ⟨ℓ,⟨⟨pos,Complex.I,η,hi,he,?_⟩⟩,?_⟩
  · intro z hz
    let u := cayley Complex.I η ((exp ℓ : ℂ)*z)
    have hu : u ∈ ball (0:ℂ) 1 := by
      refine cayley_ball hi he ?_
      rw [← Complex.real_smul,Complex.smul_im,smul_eq_mul]
      exact mul_pos (exp_pos _) hz
    have d : 1 - star b * u ≠ 0 := by
      have hv : ‖u‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hu
      have small : ‖star b * u‖ < 1 := by
        rw [norm_mul,norm_star]
        exact mul_lt_one_of_nonneg_of_lt_one_left h.le k hv.le
      intro e
      rw [← sub_eq_zero.mp e,norm_one] at small
      exact (lt_irrefl _ small)
    change p u = _
    rw [← deck u hu,(div_eq_iff d).mpr (cross z hz)]
  · have e := cross Complex.I hi
    rw [cayley_self, zero_mul, sub_eq_zero] at e
    have dist := displacement_axis hi he ℓ
    rw [cayley_self,e] at dist
    exact dist

#print axioms pure_translation
end
end Bolza.Tube
