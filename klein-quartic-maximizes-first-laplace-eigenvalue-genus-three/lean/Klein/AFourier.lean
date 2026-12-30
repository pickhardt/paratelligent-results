import AJacobian
import HWCollar

/-! Fourier propagation for the lifted harmonic differential.
Here r is signed distance, and k is an integer frequency. In the
flat collar coordinate the imaginary part is arctan(sinh r). -/
namespace Klein.Core.Cylinder
open Real MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

/-- Solve the scalar transport equation on each Fourier coefficient. -/
theorem transport {c : ℝ → ℂ} {b : ℝ}
    (ode : ∀ r, HasDerivAt c ((-b / cosh r) • c r) r) (r : ℝ) :
    c r = exp (-b * arctan (sinh r)) • c 0 := by
  let F (x : ℝ) := b * arctan (sinh x)
  have d (x : ℝ) : HasDerivAt F (b / cosh x) x := by
    convert ((hasDerivAt_sinh x).arctan).const_mul b using 1
    rw [show 1 + sinh x ^ 2 = cosh x ^ 2 from (cosh_sq' x).symm]
    field_simp [(cosh_pos x).ne']
    ring
  have p (x : ℝ) : HasDerivAt (fun t => exp (F t) • c t) 0 x := by
    convert (d x).exp.smul (ode x) using 1
    rw [smul_smul, ← add_smul, show exp (F x) * (-b / cosh x) +
        exp (F x) * (b / cosh x) = 0 by ring, zero_smul]
  have h := is_const_of_deriv_eq_zero (fun x => (p x).differentiableAt)
    (fun x => (p x).deriv) 0 r
  have k : c 0 = exp (F r) • c r := by simpa only [F, sinh_zero, arctan_zero,
    mul_zero, exp_zero, one_smul] using h
  rw [k, smul_smul, ← exp_add, show -b * arctan (sinh r) + F r = 0 by unfold F; ring,
    exp_zero, one_smul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℝ}

/-- The flat coefficient of a holomorphic quadratic differential.
The Fourier coefficients use normalization 1/√L. The differential
equation is the Cauchy–Riemann equation tested against one character. -/
structure Flat (u : Lift L μ) (f : Ω → ℝ) where
  F : ℝ → ℝ → ℂ
  smooth : Continuous F.uncurry
  localNorm : ∀ r s, ‖F r s‖^2 = cosh r^4 * f (u.proj (point s r))
  a : ℤ → ℝ → ℂ
  parseval : ∀ r, HasSum (fun k => ‖a k r‖^2) (∫ s, ‖F r s‖^2 ∂arc L)
  cr : ∀ k r, HasDerivAt (a k) ((-(2*π*k/L) / cosh r) • a k r) r
  mean : (a 0 0).re = (∫ s, (F 0 s).re ∂arc L) / √L

namespace Flat
variable {u : Lift L μ} {f : Ω → ℝ} {x : Box.Point}
    (d : Flat u f) (ref : Box.Reference L x)

def density (r : ℝ) := ∫ s, ‖d.F r s‖^2 ∂arc L

theorem regular : Continuous d.density := by
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun r s => ‖d.F r s‖^2) (d.smooth.norm.pow 2) isCompact_Icc

theorem scale (r : ℝ) : d.density r = cosh r^4 * u.circle f r := by
  simp only [density, Lift.circle, d.localNorm, integral_const_mul]

theorem core {X Y : ℝ → ℝ} (fr : ∀ s ∈ Icc 0 L, X s ^ 2 + Y s ^ 2 = f (u.proj (point s 0))) :
    u.circle f 0 = energy L X Y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := L))] with s hs
  exact (fr s hs).symm

theorem expansion (r : ℝ) : HasSum
    (fun k : ℤ => ‖d.a k 0‖^2 * exp ((-4*π*k/L) * arctan (sinh r))) (d.density r) := by
  convert d.parseval r using 1
  funext k
  rw [transport (d.cr k) r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq (exp _),
    ← exp_add, mul_comm _ (‖d.a k 0‖^2)]
  congr 2
  ring

def modes {X Y : ℝ → ℝ} {t : ℝ} (r : Box.Reference L x)
    (i : Integrable f μ) (pos : ∀ p, 0 ≤ f p) (mass : (∫ p, f p ∂μ) = t^2)
    (fr : ∀ s ∈ Icc 0 L, X s ^ 2 + Y s ^ 2 = f (u.proj (point s 0))) :
    Modes t L X Y :=
  toModes (mass ▸ u.slices r i pos : Slices (t^2) (u.circle f)) (fun k => d.a k 0)
    d.density d.regular (core fr) (fun a _ => d.scale a) (fun a _ => d.expansion a)

def gradient {g : ℝ} (r : Box.Reference L x)
    (i : Integrable f μ) (pos : ∀ p, 0 ≤ f p) (mass : (∫ p, f p ∂μ) = g)
    (vary : g = ∫ s, (d.F 0 s).re ∂arc L) : WolpertData.Gradient g L where
  X := fun s => (d.F 0 s).re
  Y := fun s => (d.F 0 s).im
  modes := d.modes r i pos (by rw [sq_sqrt (mass ▸ integral_nonneg pos), mass]) (by
    intro s _
    have k := d.localNorm 0 s
    rw [Complex.sq_norm, Complex.normSq_apply, cosh_zero, one_pow, one_mul] at k
    simpa only [sq] using k)
  variation := by
    change g = √L * (d.a 0 0).re
    have hL : 0 < L := by linarith only [r.bounds.1]
    rw [d.mean, ← vary]
    field_simp [(sqrt_pos.mpr hL).ne']

#print axioms modes
#print axioms gradient
end Flat
end
end Klein.Core.Cylinder
