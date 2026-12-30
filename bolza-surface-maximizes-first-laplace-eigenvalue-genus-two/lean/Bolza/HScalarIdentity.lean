import HScalarPartials

/-! # The polar Laplacian

The two Hessian terms give the trace in the orthogonal radial and
angular directions. The two acceleration terms leave the coefficient
cosh(t)/sinh(t) of the first radial derivative. -/
namespace Bolza.Quasi.Surface.PolarDisk
open Filter Topology Metric Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

private theorem combine (t : ℝ) (p : 0 < t) (a b ℓ : ℝ) :
    (K t * (K t * a) + (-K t * R t)*ℓ) +
      cosh t / sinh t * (K t * ℓ) +
      (sinh t ^ 2)⁻¹ * (R t * (R t * b) + R t * (-ℓ)) =
      K t ^ 2 * (a + b) := by
  have s := (sinh_pos_iff.mpr p).ne'
  have e : cosh t = 1 + sinh t * R t := by
    unfold R
    field_simp
    linarith only [cosh_sq_sub_sinh_sq t]
  rw [e,scale]
  field_simp
  ring

variable {f g : ℂ → ℝ} (law : DiskEquation f g)
include law

theorem polar_eq {t : ℝ} (p : 0 < t) (θ : ℝ) :
    accel f t θ + cosh t / sinh t * slope f t θ +
      (sinh t ^ 2)⁻¹ * turn2 f t θ = -g (P t θ) := by
  have b := scaled_trace (H f (P t θ)) (E θ)
  rw [unitE,one_pow,one_mul] at b
  change H f (P t θ) (E θ) (E θ) + H f (P t θ) (J θ) (J θ) = tr f (P t θ) at b
  have k := (disk_eq law (insideP t θ)).2
  rw [normP,gap] at k
  simp only [accel,slope,turn2,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,map_neg]
  rw [combine _ p,b,k]
  have ne := (Kpos t).ne'
  field_simp
  ring

theorem c_source {t : ℝ} (p : 0 < t) : Continuous (value g t) := by
  have e : value g t = fun θ => -(accel f t θ + cosh t / sinh t * slope f t θ +
      (sinh t ^ 2)⁻¹ * turn2 f t θ) := by
    funext θ
    rw [polar_eq law p,neg_neg]
    rfl
  rw [e]
  have d : Continuous (fun θ : ℝ => (t,θ)) := continuous_const.prodMk continuous_id
  exact ((((c_accel law).comp d).add (continuous_const.mul ((c_slope law).comp d))).add
    (continuous_const.mul (c_turn2 law t))).neg

#print axioms polar_eq
end
end Bolza.Quasi.Surface.PolarDisk
