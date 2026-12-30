import VSectorCalc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating the radial mass over the angular interval gives one
copy of the exact hyperbolic triangle area. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Real Column MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 29000

private def primitive (φ : ℝ) := arcsin (sin φ / (2*sin t₀)) - φ

private theorem sine_pos : 0 < sin t₀ := by linarith only [st.1]

private theorem primitive_deriv {φ : ℝ} (h : φ ∈ Set.Icc (0:ℝ) t₀) :
    HasDerivAt primitive (2*cutoff φ^2 / (1-cutoff φ^2)) φ := by
  let k := 2*sin t₀
  have pk : 0 < k := mul_pos (by norm_num) sine_pos
  have l : -(π/2) ≤ φ := by linarith only [pi_pos,h.1]
  have u : t₀ ≤ π/2 := by unfold t₀; linarith only [pi_pos]
  have b := sin_le_sin_of_le_of_le_pi_div_two l u h.2
  have m : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith only [u,h.2,pi_pos])
  have n : sin φ / k < 1 := (div_lt_one pk).mpr (by unfold k; linarith only [b,sine_pos])
  have p : 0 ≤ sin φ / k := div_nonneg m pk.le
  have deriv := ((hasDerivAt_arcsin (x:=sin φ / k) (by linarith only [p]) n.ne).comp φ
    ((hasDerivAt_sin φ).div_const k)).sub (hasDerivAt_id' φ)
  have eq : 1 - (sin φ / k)^2 = (cos φ ^ 2 - (t eta^2-3)) / k^2 := by
    rw [div_pow,←div_self (pow_ne_zero 2 pk.ne'),←sub_div]
    congr 1
    unfold k
    rw [radial_sq]
    linear_combination -(sin_sq_add_cos_sq φ)
  rw [cutoff_identity h]
  apply deriv.congr_deriv
  rw [eq,sqrt_div (cutoff_disc h).le,sqrt_sq pk.le]
  have d := (sqrt_pos.mpr (cutoff_disc h)).ne'
  field_simp
  ring

theorem cutoff_integral : (∫ φ in (0:ℝ)..t₀, 2*cutoff φ^2 / (1-cutoff φ^2)) = π/42 := by
  have h : 0 ≤ t₀ := by unfold t₀; positivity
  have c : ContinuousOn (fun φ => 2*cutoff φ^2 / (1-cutoff φ^2)) (Set.Icc (0:ℝ) t₀) := by
    apply ContinuousOn.div (continuousOn_const.mul (cutoff_cont.pow 2))
      (continuousOn_const.sub (cutoff_cont.pow 2))
    intro φ hφ
    have d : 0 < 1-cutoff φ^2 := by nlinarith only [(cutoff_bounds hφ).1,(cutoff_bounds hφ).2]
    exact d.ne'
  have e : sin t₀ / (2*sin t₀) = sin (π/6) := by
    rw [sin_pi_div_six,div_eq_div_iff (mul_pos (by norm_num) sine_pos).ne' (by norm_num)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive)
    (fun φ hφ => primitive_deriv (by rwa [Set.uIcc_of_le h] at hφ))
    (c.intervalIntegrable_of_Icc h),primitive,primitive,e,
    arcsin_sin (by linarith only [pi_pos]) (by linarith only [pi_pos]),
    sin_zero,zero_div,arcsin_zero,t₀]
  ring

#print axioms cutoff_integral
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
