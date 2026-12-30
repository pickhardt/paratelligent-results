import GeoDiskRadius

/-! # The midpoint test for a minimizing displacement

Write the disk isometry as a rotation after the automorphism taking b
to zero. The hyperbolic midpoint z of zero and b is sent to −z by
that automorphism. A further rotation can only decrease the displacement
there, with equality exactly when the rotation is trivial. -/
namespace Bolza.Tube
open Metric Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

private theorem midpoint_flip (b : ℂ) {r : ℝ} (hr : 0 < r) (hr₂ : r^2 = 1-‖b‖^2) :
    let z := b / ((1+r : ℝ) : ℂ)
    (z-b) / (1-star b*z) = -z := by
  have hq : 0 < 1+r := by positivity
  have den : 1 - star b * (b / ((1+r : ℝ) : ℂ)) = (r : ℂ) := by
    have sub : 1 - ‖b‖^2/(1+r) = r := by
      field_simp
      linarith only [hr₂]
    rw [← mul_div_assoc, Complex.star_def, mul_comm _ b, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, sub]
  dsimp only
  rw [den,div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.ofReal_add,Complex.ofReal_one]
  have q0 : 1 + (r:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hq.ne'
  field_simp
  ring

private theorem midpoint_ratio {r B G : ℝ} (hr : 0 < r) (hb : 0 < B)
    (h : 2*B^2/r^2 ≤ 2*(G*(B/(1+r)))^2 / ((2*r/(1+r))*(2*r/(1+r)))) :
    4 ≤ G^2 := by
  have hq : 0 < 1+r := by positivity
  have e : 2*(G*(B/(1+r)))^2 / ((2*r/(1+r))*(2*r/(1+r))) =
      G^2 * (B^2/(2*r^2)) := by
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < B^2/(2*r^2))
  exact le_trans (le_of_eq (by ring : 4 * (B^2/(2*r^2)) = 2*B^2/r^2)) (h.trans_eq e)

theorem midpoint {b η : ℂ} (hb : b ∈ Metric.ball (0:ℂ) 1) (hn : b ≠ 0) (he : ‖η‖ = 1)
    (least : ∀ z ∈ Metric.ball (0:ℂ) 1,
      coshDist 0 b ≤ coshDist z (η * ((z-b)/(1-star b*z)))) : η = 1 := by
  rw [mem_ball_zero_iff] at hb
  let r := Real.sqrt (1-‖b‖^2)
  have hp := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hb (by decide : 2 ≠ 0))
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr₂ : r^2 = 1 - ‖b‖^2 := Real.sq_sqrt hp.le
  have hq : 0 < 1+r := by positivity
  let z := b / ((1+r : ℝ) : ℂ)
  have hz : ‖z‖ = ‖b‖/(1+r) := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hball : z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, hz, div_lt_iff₀ hq]
    linarith only [hb,hr]
  have defect : 1 - ‖z‖^2 = 2*r/(1+r) := by
    rw [hz]
    field_simp
    linarith only [congrArg (fun a : ℝ => a * (1+r)) hr₂]
  have flip : (z-b)/(1-star b*z) = -z := midpoint_flip b hr hr₂
  have h := least z hball
  rw [flip, coshDist, coshDist, zero_sub, norm_neg, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, one_mul, ← hr₂, mul_neg, sub_neg_eq_add,
    show z + η * z = (1+η) * z by ring, norm_mul, norm_neg, norm_mul, he, one_mul,
    defect, hz, add_le_add_iff_left] at h
  have g := midpoint_ratio hr (norm_pos_iff.mpr hn) h
  have para := parallelogram_law_with_norm ℝ (1:ℂ) η
  rw [norm_one, he] at para
  have n : ‖1 - η‖ = 0 := by nlinarith only [g, para, norm_nonneg (1-η)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp n)).symm

#print axioms midpoint
end
end Bolza.Tube
