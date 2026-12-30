import EighteenDensity
import EighteenCorrectionPoint

/-! # Inverting the metric and bounding the first variation remainder

The covector in an original orthonormal frame is a = h + b conj(h).
Here h is the target gradient after conformal scaling and a change of phase.
The integral estimate below therefore has no input bound for the energy. -/
namespace Bolza.Deformation
open Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem cofactor {a b h : ℂ} (e : a = h + b*conj h) :
    ‖a - b*conj a‖^2 = (1-‖b‖^2)^2 * ‖h‖^2 := by
  have eq : a - b*conj a = ((1-‖b‖^2:ℝ):ℂ)*h := by
    rw [e,map_add,map_mul,starRingEnd_self_apply,Complex.ofReal_sub,Complex.ofReal_one,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem energy_identity {a b h g : ℂ} {u : ℝ} (e : a = h + b*conj h)
    (scale : ‖h‖^2 = exp (2*u)*‖g‖^2) :
    (1-‖b‖^2)*(jac b u * ‖g‖^2) =
      (1+‖b‖^2)*‖a‖^2 + Correct.V b a a := by
  have v := cofactor e
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_conj,map_mul,starRingEnd_self_apply,
    show a * (conj b*a) = conj b*a*a by ring,scale] at v
  unfold Correct.V jac
  linarith only [v]

private theorem excess {r e n d v t : ℝ} (pos : 0 ≤ r) (bd : r ≤ 0.535*t)
    (ht : t ≤ 0.04) (hn : 0 ≤ n) (hd : d = e-n-v)
    (eq : (1-r^2)*e = (1+r^2)*n+v) (lin : v ≤ 2*r*n) :
    (1-0.535*t)*d ≤ 2*0.287*t^2*n := by
  have h : 0 < 1+r := by positivity
  have cap : r^2 ≤ 0.287*t^2 := by
    linarith only [sq_nonneg t,pow_le_pow_left₀ pos bd 2]
  have one : (1-r)*d ≤ 2*r^2*n := by
    apply le_of_mul_le_mul_left _ h
    rw [hd]
    linarith only [eq,mul_le_mul_of_nonneg_left lin (sq_nonneg r)]
  rcases le_total 0 d with a|a
  · linarith only [one,mul_le_mul_of_nonneg_right bd a,mul_le_mul_of_nonneg_right cap hn]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht]) a).trans (by positivity)

theorem first_error {a b h g : ℂ} {u t : ℝ} (e : a = h + b*conj h)
    (scale : ‖h‖^2 = exp (2*u)*‖g‖^2) (bd : ‖b‖ ≤ 0.535*t) (ht : t ≤ 0.04) :
    (1-0.535*t)*(jac b u*‖g‖^2-‖a‖^2-Correct.V b a a) ≤ 2*0.287*t^2*‖a‖^2 := by
  apply excess (norm_nonneg b) bd ht (sq_nonneg _) rfl (energy_identity e scale)
  simpa only [sq,← mul_assoc] using (le_abs_self _).trans (Correct.V_abs b a a)

#print axioms first_error
end
end Bolza.Deformation
