import RTrace

/-! For a normalized matrix lifting a disk motion, the intrinsic
half-trace square agrees with the square of its real diagonal part. -/
namespace Klein.Stability.Tiles.Triangulation.Motion
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

theorem trace_lift (f : Motion) (α β : ℂ) (unit : ‖α‖^2 - ‖β‖^2 = 1)
    (o : f.origin = β / conj α) (p : f.phase = α / conj α) :
    f.halfTraceSq = α.re^2 := by
  have an : conj α ≠ 0 := by
    have : 0 < ‖α‖^2 := by linarith only [unit,sq_nonneg ‖β‖]
    exact norm_ne_zero_iff.mp (by rw [Complex.norm_conj]; intro h; simp [h] at this)
  have gap : (1-‖f.origin‖^2)*‖α‖^2 = 1 := by
    rw [sub_mul,one_mul,←mul_pow,← Complex.norm_conj α,←norm_mul,(eq_div_iff an).mp o,
      Complex.norm_conj]
    exact unit
  have phase : ‖1+f.phase‖^2 = 2*(1+f.phase.re) := by
    have e : ((‖1+f.phase‖^2:ℝ):ℂ) = 1 + f.phase + conj f.phase + 1 := by
      rw [←mulbar,map_add,map_one]
      linear_combination f.unit_prod
    have u := congrArg Complex.re e
    simp only [Complex.ofReal_re,Complex.add_re,Complex.one_re,Complex.conj_re] at u
    linarith only [u]
  have lift : (1+f.phase)*conj α = ((2*α.re:ℝ):ℂ) := by
    rw [add_mul,one_mul,(eq_div_iff an).mp p]
    apply Complex.ext <;> simp
    ring
  have t := congrArg (fun z : ℂ => ‖z‖^2) lift
  simp only [norm_mul,mul_pow,Complex.norm_conj,phase,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] at t
  have pos : 0 < 1-‖f.origin‖^2 := by nlinarith only [f.gap,norm_nonneg f.origin]
  rw [halfTraceSq,div_eq_iff (by positivity)]
  linear_combination (1-‖f.origin‖^2)/2 * t - (1+f.phase.re) * gap

#print axioms trace_lift
end
end Klein.Stability.Tiles.Triangulation.Motion
