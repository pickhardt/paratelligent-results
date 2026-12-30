import PeriodArcOutside
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Remove the three roots outside the integration circle. Their product
has a single-valued square root on the closed disk, including at points
where a factor in the full lift would vanish. -/
namespace Bolza.PC.RoundPath
open Complex (I)
open Metric
noncomputable section
set_option maxHeartbeats 1300000

theorem outside_diff {z : ℂ} (h : ℕ) (hz : ‖z - 1/2‖ < 1) :
    DifferentiableAt ℂ (outside h) z := by
  have a := abs_lt.mp ((Complex.abs_re_le_norm (z - 1/2)).trans_lt hz)
  have b := abs_lt.mp ((Complex.abs_im_le_norm (z - 1/2)).trans_lt hz)
  norm_num at a b
  have p : z+1 ∈ Complex.slitPlane := by
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [a.1]
  have q : z-I ∈ Complex.slitPlane := by
    right
    rw [Complex.sub_im,Complex.I_im]
    linarith only [b.2]
  have r : z+I ∈ Complex.slitPlane := by
    right
    rw [Complex.add_im,Complex.I_im]
    linarith only [b.1]
  have dp : DifferentiableAt ℂ (fun z => R (z+1)) z :=
    (R_diff p).comp (g := R) z (show DifferentiableAt ℂ (fun z : ℂ => z+1) z by fun_prop)
  have dq : DifferentiableAt ℂ (fun z => R (z-I)) z :=
    (R_diff q).comp (g := R) z (show DifferentiableAt ℂ (fun z : ℂ => z-I) z by fun_prop)
  have dr : DifferentiableAt ℂ (fun z => R (z+I)) z :=
    (R_diff r).comp (g := R) z (show DifferentiableAt ℂ (fun z : ℂ => z+I) z by fun_prop)
  exact ((differentiableAt_id'.pow h).div ((dp.mul dq).mul dr)
    (by simp [R,Complex.exp_ne_zero]))

theorem outside_on (h : ℕ) :
    DifferentiableOn ℂ (outside h) (closedBall (1/2) (3/4)) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  exact (outside_diff h (hz.trans_lt (by norm_num))).differentiableWithinAt

theorem inner_cosine (t : ℝ) :
    ((1/2:ℂ) + (Real.cos t:ℂ)/2) ∈ ball (1/2:ℂ) (3/4) := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_div,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat]
  linarith only [Real.abs_cos_le_one t]

theorem path_angle (s : ℝ) :
    path s = circleMap (1/2) (3/4) (2*Real.pi*s) := by
  simp [path,circleMap]

theorem path_rate (s : ℝ) :
    deriv path s = (2*Real.pi) • deriv (circleMap (1/2) (3/4)) (2*Real.pi*s) := by
  have f : path = circleMap (1/2) (3/4) ∘ (fun t => 2*Real.pi*t) := funext path_angle
  have a := (hasDerivAt_circleMap (1/2) (3/4) (2*Real.pi*s)).scomp s
    ((hasDerivAt_id' s).const_mul (2*Real.pi))
  rw [f,deriv_circleMap]
  simpa only [mul_one] using a.deriv

/-- Reparametrize the counterclockwise circle from angles to the unit interval. -/
theorem path_integral (f : ℂ → ℂ) :
    (∫ s in (0:ℝ)..1, deriv path s * f (path s)) = circleIntegral f (1/2) (3/4) := by
  have a := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => deriv (circleMap (1/2) (3/4)) t • f (circleMap (1/2) (3/4) t)) (2*Real.pi)
  rw [mul_zero,mul_one,← intervalIntegral.integral_smul] at a
  refine Eq.trans ?_ a
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [path_rate,path_angle,smul_eq_mul,smul_mul_assoc]

theorem arc_cauchy (h : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..1, deriv path s * outside h (path s) *
      (path s - ((1/2:ℂ) + (Real.cos t:ℂ)/2))⁻¹) =
    ((2 * Real.pi : ℝ):ℂ) * Complex.I * outside h ((1/2:ℂ) + (Real.cos t:ℂ)/2) := by
  let x := (1/2:ℂ) + (Real.cos t:ℂ)/2
  calc
    _ = ∫ s in (0:ℝ)..1, deriv path s *
        ((path s - x)⁻¹ • outside h (path s)) := by
          apply intervalIntegral.integral_congr
          intro s _
          dsimp only [x,smul_eq_mul]
          ring
    _ = circleIntegral (fun z => (z-x)⁻¹ • outside h z) (1/2) (3/4) :=
      path_integral (fun z => (z-x)⁻¹ • outside h z)
    _ = _ := by
      simpa only [x,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] using
        (outside_on h).circleIntegral_sub_inv_smul (inner_cosine t)

#print axioms arc_cauchy
end
end Bolza.PC.RoundPath
