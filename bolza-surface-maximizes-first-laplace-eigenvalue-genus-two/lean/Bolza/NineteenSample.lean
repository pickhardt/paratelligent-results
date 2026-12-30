import EighteenFirstReplace

/-! # Normalization of the scalar samples

The L² error of the unnormalized replacement also controls the
change of its normalization factor by the reverse triangle inequality.
We compare the two vectors after scaling by the original norm. -/
namespace Bolza.Quasi
noncomputable section
set_option maxHeartbeats 2400000
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem normalize_bound (u v : H) (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖u‖ * ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v-u‖ := by
  let w := ‖v‖⁻¹ • v
  have wv : ‖v‖ • w = v := by rw [show w = ‖v‖⁻¹ • v from rfl,smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  have unit : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  have scale : ‖‖u‖ • w - v‖ ≤ ‖v-u‖ := by
    calc
      _ = ‖‖u‖ • w - ‖v‖ • w‖ := by rw [wv]
      _ = |‖u‖ - ‖v‖| := by rw [← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one]
      _ ≤ ‖v-u‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  calc
    _ = ‖‖u‖ • (w - ‖u‖⁻¹ • u)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    _ = ‖‖u‖ • w - u‖ := by rw [smul_sub,smul_smul ‖u‖ ‖u‖⁻¹ u,mul_inv_cancel₀ hu.ne',one_smul]
    _ ≤ ‖‖u‖ • w - v‖ + ‖v-u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (‖u‖ • w) v u
    _ ≤ _ := by rw [two_mul]; exact add_le_add scale le_rfl

def valueSample {d : ℝ} (hd : 0.000000601 ≤ d) (u v g : H) (hu : 0.39 ≤ ‖u‖)
    (close : ‖v-u‖^2 ≤ 4*Real.pi*0.00000000001^2) (unit : ‖g‖ = 1)
    (h : ‖g - ‖v‖⁻¹ • v‖ ≤ 2*0.0000003) : First.Sample H 1 d where
  poly := ‖u‖⁻¹ • u
  field := g
  old := by
    have pos : 0 < ‖u‖ := by linarith only [hu]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  new := unit.le
  close := by
    have diff : ‖v-u‖ ≤ 0.00000000004 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [close,Real.pi_lt_four]
    have hv : 0 < ‖v‖ := by
      linarith only [hu,diff,(abs_le.mp (abs_norm_sub_norm_le v u)).1]
    have err := normalize_bound u v (by linarith only [hu]) hv
    have scaled := mul_le_mul_of_nonneg_right hu (norm_nonneg (‖v‖⁻¹ • v - ‖u‖⁻¹ • u))
    have tri := dist_triangle g (‖v‖⁻¹ • v) (‖u‖⁻¹ • u)
    simp only [dist_eq_norm] at tri
    exact tri.trans (by linarith only [err,scaled,hd,h,diff])

#print axioms valueSample
end
end Bolza.Quasi
