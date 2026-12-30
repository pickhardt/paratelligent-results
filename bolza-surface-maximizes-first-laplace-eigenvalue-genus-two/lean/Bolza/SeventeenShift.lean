import GeoDiskRadius

/-! # Changing centers in the Poincaré disk

The map carrying b to zero is a fractional linear translation followed
by a rotation. Its inverse undoes the rotation and translates by −b.
The change in the metric density cancels the denominator of the squared
Euclidean distance to the new origin. -/
namespace Bolza.Tube
open Set Metric Topology Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def shift (b r z : ℂ) := r * ((z-b)/(1-star b*z))

theorem shift_zero (b r : ℂ) : shift b r b = 0 := by simp [shift]

variable {b r z : ℂ}

theorem shift_denom (hb : b ∈ ball (0:ℂ) 1) (hz : z ∈ ball (0:ℂ) 1) :
    1 - star b * z ≠ 0 := by
  rw [mem_ball, dist_zero_right] at hb hz
  have h : ‖star b * z‖ < 1 := by
    rw [norm_mul, norm_star]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hb hz.le
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact (lt_irrefl _ h)

private theorem shift_pos (hb : b ∈ ball (0:ℂ) 1) : 0 < 1-‖b‖^2 := by
  rw [mem_ball, dist_zero_right] at hb
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hb (by decide))

theorem shift_defect (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) :
    1 - ‖shift b r z‖^2 = (1-‖b‖^2)*(1-‖z‖^2) / ‖1-star b*z‖^2 := by
  have de : ‖1-star b*z‖^2 - ‖z-b‖^2 = (1-‖b‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hn := norm_ne_zero_iff.mpr (shift_denom hb hz)
  rw [shift, norm_mul, hr, one_mul, norm_div, div_pow, ← de,
    sub_div, div_self (pow_ne_zero 2 hn)]

theorem shift_ball (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1) :
    MapsTo (shift b r) (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
  intro z hz
  have h : 0 < 1 - ‖shift b r z‖^2 := by
    rw [shift_defect hb hr hz]
    exact div_pos (mul_pos (shift_pos hb) (shift_pos hz))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (shift_denom hb hz)))
  rw [mem_ball, dist_zero_right]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (sub_pos.mp h)

theorem shift_cont (hb : b ∈ ball (0:ℂ) 1) (_hr : ‖r‖ = 1) :
    ContinuousOn (shift b r) (ball (0:ℂ) 1) :=
  continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (fun _ h => shift_denom hb h))

theorem shift_dist (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) :
    coshDist 0 (shift b r z) = coshDist b z := by
  have hd := norm_ne_zero_iff.mpr (shift_denom hb hz)
  have p := (shift_pos hb).ne'
  have q := (shift_pos hz).ne'
  rw [coshDist, coshDist, shift_defect hb hr hz, zero_sub, norm_neg, shift,
    norm_mul, hr, one_mul, norm_div, div_pow, norm_sub_rev z b, norm_zero]
  simp only [Complex.star_def] at hd ⊢
  norm_num
  field_simp

private theorem neg_center (hb : b ∈ ball (0:ℂ) 1) : -b ∈ ball (0:ℂ) 1 := by
  simpa [mem_ball] using hb

private theorem shift_cancel (hb : b ∈ ball (0:ℂ) 1) (hz : z ∈ ball (0:ℂ) 1) :
    shift (-b) 1 (shift b 1 z) = z := by
  have h₁ := shift_denom hb hz
  have h₂ := shift_denom (neg_center hb) (shift_ball hb (norm_one (α := ℂ)) hz)
  rw [shift, one_mul, div_eq_iff h₂, shift, one_mul, star_neg]
  simp only [Complex.star_def] at h₁ ⊢
  field_simp
  ring

private def undo (b r z : ℂ) := shift (-b) 1 (r⁻¹ * z)

private theorem undo_ball (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) : undo b r z ∈ ball (0:ℂ) 1 := by
  apply shift_ball (neg_center hb) (norm_one (α := ℂ))
  simpa only [mem_ball, dist_zero_right, norm_mul, norm_inv, hr, inv_one, one_mul] using hz

private theorem shift_undo (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) : shift b r (undo b r z) = z := by
  have hz' : r⁻¹ * z ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_mul, norm_inv, hr, inv_one, one_mul] using hz
  have h := shift_cancel (neg_center hb) hz'
  rw [neg_neg] at h
  have r0 : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  rw [show shift b r (undo b r z) = r * shift b 1 (shift (-b) 1 (r⁻¹ * z)) by
    simp only [shift,undo,one_mul], h, mul_inv_cancel_left₀ r0]

theorem shift_bij (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1) :
    BijOn (shift b r) (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
  refine ⟨shift_ball hb hr, ?_, fun z hz => ⟨_, undo_ball hb hr hz, shift_undo hb hr hz⟩⟩
  have r0 : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  intro z hz w hw e
  have eq : shift b 1 z = shift b 1 w := by
    simp only [shift,one_mul] at e ⊢
    exact mul_left_cancel₀ r0 e
  exact (shift_cancel hb hz).symm.trans ((congrArg (shift (-b) 1) eq).trans (shift_cancel hb hw))

theorem shift_open (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (V : Set ℂ) (hV : V ∈ 𝓝 b) :
    shift b r '' (V ∩ ball 0 1) ∈ 𝓝 (0:ℂ) := by
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have h : ContinuousAt (undo b r) 0 := by
    have c := (shift_cont (neg_center hb) (norm_one (α := ℂ))).continuousAt
      (isOpen_ball.mem_nhds h₀)
    have d : ContinuousAt (shift (-b) 1) (r⁻¹ * (0:ℂ)) := by simpa using c
    exact d.comp (continuous_const.mul continuous_id').continuousAt
  have e : undo b r 0 = b := by simp [undo, shift]
  have v : undo b r ⁻¹' V ∈ 𝓝 (0:ℂ) := h.preimage_mem_nhds (by rwa [e])
  filter_upwards [v, isOpen_ball.mem_nhds h₀] with z hz hball
  exact ⟨undo b r z, ⟨hz,undo_ball hb hr hball⟩, shift_undo hb hr hball⟩

#print axioms shift_ball
#print axioms shift_zero
#print axioms shift_bij
#print axioms shift_cont
#print axioms shift_open
#print axioms shift_dist

end
end Bolza.Tube
