import WBochnerTests

/-! # The one-form test associated to a planar function

The factor from the hyperbolic metric exactly cancels the connection
term in the raising operator. Multiplying first by the square of the
disk factor avoids differentiating a quotient.
-/
namespace Bolza.Poincare.Center.Probe
open Complex Filter Topology Metric Lowering
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def profile (ψ : ℂ → ℂ) (z : ℂ) := (-4:ℂ) * conj (ψ z) / gap z ^ 2

variable {ψ : ℂ → ℂ} {z : ℂ}

private theorem gap_smooth : ContDiffAt ℝ 2 gap z :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

theorem profile_smooth (hz : z ∈ ball (0:ℂ) 1) (h : ContDiffAt ℝ 2 ψ z) :
    ContDiffAt ℝ 2 (profile ψ) z := by
  have n : gap z ≠ 0 := gap_ne (by simpa only [mem_ball,dist_zero_right] using hz)
  unfold profile
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.comp z h)).mul
    ((gap_smooth.pow 2).inv (pow_ne_zero 2 n))

private theorem diff_conj (h : DifferentiableAt ℝ ψ z) :
    D (-I) (fun w => conj (ψ w)) z = conj (D I ψ z) := by
  change D (-I) (conjCLE ∘ ψ) z = _
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt h,conjCLE.fderiv]
  change (conj (fderiv ℝ ψ z 1) + -I * conj (fderiv ℝ ψ z I)) * (1/2) = _
  simp [map_ofNat]

theorem profile_adj (hz : z ∈ ball (0:ℂ) 1) (h : ContDiffAt ℝ 2 ψ z) :
    gap z ^ 2 * adj2 (profile ψ) z = 4 * conj (D I ψ z) := by
  have n : gap z ≠ 0 := gap_ne (by simpa only [mem_ball,dist_zero_right] using hz)
  have eq : (fun w => (gap w * gap w) * profile ψ w) =ᶠ[𝓝 z]
      fun w => (-4:ℂ) * conj (ψ w) := by
    filter_upwards [gap_smooth.continuousAt.eventually_ne n] with w hw
    rw [profile,← sq,mul_div_cancel₀ _ (pow_ne_zero 2 hw)]
  have u : DifferentiableAt ℝ gap z := gap_smooth.differentiableAt (by norm_num)
  have v := (profile_smooth hz h).differentiableAt (by norm_num)
  have w := h.differentiableAt (by norm_num)
  have d : DifferentiableAt ℝ (fun w => conj (ψ w)) z :=
    conjCLE.differentiableAt.comp z w
  have e : D (-I) (fun w => gap w * gap w * profile ψ w) z =
      D (-I) (fun w => (-4:ℂ) * conj (ψ w)) z := by
    unfold D
    rw [eq.fderiv_eq]
  rw [D_mul _ (u.mul u) v,D_mul _ u u,gapHol,
    D_mul _ (differentiableAt_const _) d,
    D_const,diff_conj w] at e
  have k : gap z * connection z = 2 * conj z := by
    rw [connection,mul_left_comm, mul_inv_cancel₀ n,mul_one]
  unfold adj2
  linear_combination -e + gap z * profile ψ z * k

theorem raised_chart {g : ℂ → ℂ} {a : ℂ} (hz : z ∈ ball (0:ℂ) 1)
    (h : ContDiffAt ℝ 2 ψ z) (unit : ‖a‖ = 1)
    (change : adj2 (profile ψ) z = (a/gap z)^2 * adj2 g 0) :
    raised g = a^2 * D I ψ z := by
  have n : gap z ≠ 0 := gap_ne (by simpa only [mem_ball,dist_zero_right] using hz)
  have r := profile_adj hz h
  rw [change,div_pow,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 n)] at r
  have b : a * conj a = 1 := by rw [mul_conj,normSq_eq_norm_sq,unit,one_pow,ofReal_one]
  have t := congrArg conj r
  simp only [map_mul,map_pow,conj_conj,map_ofNat] at t
  rw [raised,Complex.star_def,map_div₀,map_ofNat]
  linear_combination (a^2 / 4) * t - ((a * conj a + 1) * conj (adj2 g 0) / 4) * b

#print axioms profile_adj
#print axioms raised_chart
end
end Bolza.Poincare.Center.Probe
