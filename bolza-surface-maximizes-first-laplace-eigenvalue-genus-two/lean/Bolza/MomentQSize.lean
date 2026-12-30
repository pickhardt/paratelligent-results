import MomentQCast
import MomentDensityBase
import RadialDensity

/-! # The normalized Beltrami density in the embedded disk

Conjugation preserves the coefficient norm. The squared inverse
hyperbolic density contributes a factor of one sixteenth. Taking the
mean across the three components gives the denominator 48. -/
namespace Bolza.Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

private theorem coefficient_norm (z : ℂ) (n : ℝ) (i : ℕ) :
    ‖Cert.beltrami z i / (n:ℂ)‖^2 =
      ((1-‖z‖^2)^2/4)^2 * ‖Mirror.Q.component (fun k => z^k) i‖^2 / n^2 := by
  rw [Cert.beltrami,norm_div,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,div_pow,mul_pow,sq_abs,sq_abs]

theorem rms_disk (z : ℂ) (n : ℝ) :
    rms (fun i : Fin 3 => Cert.beltrami z i.val / (n:ℂ)) = Radial.density z n := by
  rw [rms,Fin.sum_univ_three]
  simp only [coefficient_norm,Mirror.Q.component_eval,Radial.density,
    show (0:Fin 3).val = 0 from rfl,show (1:Fin 3).val = 1 from rfl,
    show (2:Fin 3).val = 2 from rfl,if_true,if_false,zero_ne_one,one_ne_zero,
    show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem disk_upper (z : ℂ) (hz : ‖z‖^2 ≤ 0.17) (n : ℝ)
    (hn : 0.011729 ≤ 3*n^2 ∧ 3*n^2 ≤ 0.011730) :
    rms (fun i : Fin 3 => Cert.beltrami z i.val / (n:ℂ)) ≤ 0.09519 := by
  rw [rms_disk]
  exact (Radial.bounds z hz hn.1 hn.2).2

#print axioms rms_disk
#print axioms disk_upper
end
end Bolza.Moment
