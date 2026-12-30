import SeventeenCayley

/-! # Moving the origin of a disk chart

Recenter a Cayley chart at the image of w by the disk automorphism
sending that image to zero. The new chart is the Cayley chart based
at w, with a phase depending only on the two centers and the old phase.
-/
namespace Bolza.Tube
open Metric
noncomputable section
set_option maxHeartbeats 2200000

private theorem disk_denom {u v : ℂ} (hu : u ∈ ball (0:ℂ) 1)
    (hv : v ∈ ball (0:ℂ) 1) : 1 - star u * v ≠ 0 := by
  rw [mem_ball,dist_zero_right] at hu hv
  have h : ‖star u * v‖ < 1 := by
    rw [norm_mul,norm_star]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu hv.le
  intro eq
  rw [← sub_eq_zero.mp eq,norm_one] at h
  exact (lt_irrefl _ h)

theorem move_cayley {a η w : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1) (hw : 0 < w.im) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ z : ℂ, 0 < z.im →
      (cayley a η z - cayley a η w) / (1 - star (cayley a η w) * cayley a η z) =
        cayley w b z := by
  have hwa := cayley_denom ha hw
  have hs : ‖star w - a‖ = ‖w - star a‖ := by
    rw [← norm_star (w-star a), star_sub, star_star]
  have hsa := norm_ne_zero_iff.mp (hs.trans_ne (norm_ne_zero_iff.mpr hwa))
  have hη : star η * η = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,he,
      one_pow,Complex.ofReal_one]
  refine ⟨-η * ((star w - a)/(w - star a)),?_,?_⟩
  · rw [norm_mul,norm_neg,he,norm_div,hs,div_self (norm_ne_zero_iff.mpr hwa),one_mul]
  intro z hz
  have hza := cayley_denom ha hz
  have hzw := cayley_denom hw hz
  rw [div_eq_iff (disk_denom (cayley_ball ha he hw) (cayley_ball ha he hz))]
  simp only [cayley,star_mul,star_div₀,star_sub,star_star]
  rw [mul_assoc _ (star η) (η * _), ← mul_assoc (star η) η _, hη, one_mul]
  simp only [Complex.star_def] at hwa hsa hza hzw ⊢
  field_simp
  ring

#print axioms move_cayley
end
end Bolza.Tube
