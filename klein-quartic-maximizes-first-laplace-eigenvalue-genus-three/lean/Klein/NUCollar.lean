import NUParallel
/-! The constant Fourier coefficient is controlled by the integral
over each parallel. Sum the weighted estimates on disjoint collars. -/
namespace Klein.Stability
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

open Klein.Core
namespace Parallel
variable {L : ℝ} (p : Parallel L)

def density (r : ℝ) := ∫ s in (0:ℝ)..L, (p.u s r)^2 + (p.v s r)^2
def area := ∫ r in (-0.98:ℝ)..0.98, modeWeight r * p.density r

theorem regular : Continuous p.density :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun r s => (p.u s r)^2 + (p.v s r)^2)
    (((p.cu.pow 2).add (p.cv.pow 2)).comp continuous_swap) _ _

theorem variance (hl : 0 < L) (m : ℝ) (hm : p.mode 0 = L*m)
    (r : ℝ) (hr : r ∈ Icc (-0.98:ℝ) 0.98) : L*m^2 ≤ p.density r := by
  have u : Continuous (fun s => p.u s r) :=
    p.cu.comp (continuous_id.prodMk continuous_const)
  have v : Continuous (fun s => p.v s r) :=
    p.cv.comp (continuous_id.prodMk continuous_const)
  have a : IntervalIntegrable (fun s => 2*m*p.u s r) volume 0 L :=
    (continuous_const.mul u).intervalIntegrable _ _
  have b : IntervalIntegrable (fun _ => m^2) volume 0 L := intervalIntegrable_const
  have q : (∫ s in (0:ℝ)..L, 2*m*p.u s r - m^2) ≤ p.density r := by
    apply intervalIntegral.integral_mono_on hl.le (a.sub b)
      (((u.pow 2).add (v.pow 2)).intervalIntegrable _ _)
    intro s _
    nlinarith only [sq_nonneg (p.u s r - m),sq_nonneg (p.v s r)]
  rw [intervalIntegral.integral_sub a b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,← mode,p.constant hl r hr,hm] at q
  linarith only [q]

theorem mass : (∫ r in (-0.98:ℝ)..0.98, modeWeight r) = collarFactor := by
  rw [collarFactor,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => modeDeriv r)
    (modeContinuous.intervalIntegrable _ _),modePrimitive,modePrimitive,sinh_neg,cosh_neg,
    arctan_neg,show 1 + sinh 0.98 ^ 2 = cosh 0.98 ^ 2 by linarith only [sinh_sq 0.98]]
  ring

theorem control (hl : 0 < L) (m : ℝ) (hm : p.mode 0 = L*m) :
    collarFactor * (L*m^2) ≤ p.area := by
  rw [← mass,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((modeContinuous.mul continuous_const).intervalIntegrable _ _)
    ((modeContinuous.mul p.regular).intervalIntegrable _ _)
  intro r hr
  exact mul_le_mul_of_nonneg_left (p.variance hl m hm r hr) (by unfold modeWeight; positivity)

end Parallel

structure Periods (n : ℕ) where
  L : Fin n → ℝ
  length : (∑ k, L k) ≤ 8.72
  pos : ∀ k, 0 < L k
  mean : Parts →ₗ[ℝ] (Fin n → ℝ)
  data : ∀ k, Parts → Parallel (L k)
  core : ∀ k y, (data k y).mode 0 = L k * mean y k
  disjoint : ∀ y, (∑ k, (data k y).area) ≤
    Symmetry.dot y.1 y.1 + Symmetry.dot y.2 y.2

theorem Periods.bound {n : ℕ} (p : Periods n) (y : Parts) :
    collarFactor * (∑ k, p.L k * (p.mean y k)^2) ≤
      Symmetry.dot y.1 y.1 + Symmetry.dot y.2 y.2 := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ =>
    (p.data k y).control (p.pos k) (p.mean y k) (p.core k y))).trans (p.disjoint y)

#print axioms Periods.bound
end
end Klein.Stability
