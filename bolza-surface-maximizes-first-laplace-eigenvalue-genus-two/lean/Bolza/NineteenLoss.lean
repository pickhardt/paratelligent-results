import TrialCoeffs

/-! # One choice of scalar projection allowances

The gluing errors refer to ordinary area. The first-mode allowance
includes both normalization and the error from spectral projection.
This file fixes the scalar parameters. The geometric approximation
of the actual fields is a separate assertion. -/
namespace Bolza.Quasi
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

private theorem small_glue : Real.sqrt (4*Real.pi)*0.00000000001 < 0.39 := by
  have h : Real.sqrt (4*Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  linarith only [h]

private theorem quotient_times {x : ℝ} (h : 0 ≤ x) (y : ℝ) : x/y*y ≤ x := by
  by_cases z : y = 0
  · simpa only [z,mul_zero] using h
  exact (div_mul_cancel₀ x z).le

def fixedLoss (r : TrialIntegrals) : ProjectionLoss r.q :=
  let d := Real.sqrt (4*Real.pi)*0.00000000001
  let g := Real.sqrt (4*Real.pi)*(100*0.00000000001+0.0000000006)
  let s : ℝ := 0.0000003
  let e := (g+3*d)/(0.39-d)
  let f := e+Real.sqrt (4*s^4+6*s^2)
  let p := 50*Real.sqrt 2*d
  let q := (diskConstant+0.535)*(p+d)/(r.q-p-d)
  { d := d
    g := g
    e := e
    f := f
    s := s
    p := p
    q := q
    m := 2*0.535*q
    d₀ := by unfold d; positivity
    p₀ := by unfold p d; positivity
    s₀ := by unfold s; norm_num
    glue := by
      unfold d
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    gradient := by
      unfold g
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    normalize := by
      unfold e
      rw [div_mul_cancel₀ _ (sub_pos.mpr small_glue).ne']
      exact le_max_right _ _
    separation := by unfold s; norm_num
    first := add_le_add le_rfl (le_max_right _ _)
    projection := le_rfl
    disk := quotient_times (by
      have h := diskConstant_bounds.1
      unfold p d
      positivity) _
    averaged := le_rfl }

theorem fixedLoss_lower (r : TrialIntegrals) : 0.000000601 ≤ (fixedLoss r).f := by
  have pos : 0 < 0.39 - Real.sqrt (4*Real.pi)*0.00000000001 := sub_pos.mpr small_glue
  have e : 0 ≤ (fixedLoss r).e := by
    dsimp only [fixedLoss]
    exact div_nonneg (by positivity) pos.le
  have h : (0.000000601 : ℝ) ≤ Real.sqrt (4*(0.0000003:ℝ)^4+6*0.0000003^2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  exact h.trans (le_add_of_nonneg_left e)

#print axioms fixedLoss
#print axioms fixedLoss_lower
end
end Bolza.Quasi
