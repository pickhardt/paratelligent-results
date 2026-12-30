import PeriodNorm
import PeriodNormAngle

/-! Exact integral normalization after the two sheets are combined
and the exterior is inverted into the disk. The radial weight 1+r²
retains both contributions. Singularities on the boundary do not
enter the pointwise power series argument. -/
namespace Bolza.PeriodNorm
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000

def polarPoint (r t : ℝ) : ℂ := (r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)

theorem fourth (r t : ℝ) : polarPoint r t ^ 4 = point r t := by
  unfold polarPoint point wave
  rw [mul_pow,← Complex.exp_nat_mul]
  push_cast
  ring_nf

def mean (r : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..2*π, ‖1 - polarPoint r t ^ 4‖⁻¹) / (2*π)

def polar : ℝ := ∫ r in (0:ℝ)..1, (1+r^2)*mean r

private def piece (n : ℕ) (r : ℝ) := (1+r^2)*(v n*r^(8*n))

private theorem pieces (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    (1+r^2)*mean r = ∑' n, piece n r := by
  unfold mean piece
  simp_rw [fourth]
  rw [angular hr.1.le hr.2,mul_div_cancel_left₀ _ (show 2*π ≠ 0 by positivity),
    tsum_mul_left]

private theorem piece_int (n : ℕ) : IntegrableOn (piece n) (Ioo (0:ℝ) 1) := by
  refine (integrableOn_Icc_iff_integrableOn_Ioo).mp ?_
  exact (show Continuous (piece n) by unfold piece; fun_prop).integrableOn_Icc

private theorem piece_integral (n : ℕ) :
    (∫ r in Ioo (0:ℝ) 1, piece n r) = term n := by
  have split (r : ℝ) : piece n r = v n * (r^(8*n)+r^(8*n+2)) := by
    unfold piece
    rw [pow_add]
    ring
  have int (m : ℕ) : IntervalIntegrable (fun r : ℝ => r^m) volume 0 1 :=
     (continuous_id.pow m).intervalIntegrable _ _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [split]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (int _) (int _),
    integral_pow,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _), sub_zero,term,weight]
  push_cast
  ring_nf

private theorem abs_integral (n : ℕ) :
    (∫ r in Ioo (0:ℝ) 1, ‖piece n r‖) = term n := by
  rw [← piece_integral n]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  apply Real.norm_of_nonneg
  have h := hr.1
  unfold piece v
  positivity

theorem polar_eq : polar = S := by
  have conv : Summable (fun n => ∫ r in Ioo (0:ℝ) 1, ‖piece n r‖) := by
    simp_rw [abs_integral]
    exact summable
  have exchange := integral_tsum_of_summable_integral_norm
    (F:=piece) (μ:=volume.restrict (Ioo (0:ℝ) 1)) piece_int conv
  simp_rw [piece_integral] at exchange
  rw [polar,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    S,exchange]
  exact setIntegral_congr_fun measurableSet_Ioo pieces

theorem polar_bounds : 1.4281252 < polar ∧ polar < 1.4281254 := polar_eq.symm ▸ bounds

#print axioms polar_eq
#print axioms polar_bounds
end
end Bolza.PeriodNorm
