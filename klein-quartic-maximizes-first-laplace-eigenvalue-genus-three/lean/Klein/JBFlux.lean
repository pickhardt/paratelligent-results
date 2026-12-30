import HBSobolev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.ExponentialBounds
/-! # The radial divergence field

The field is grad cosh r. Its normal component on a side is sinh d,
where d is the distance from the pole to the complete supporting line.
The area density is the squared norm of the section. The boundary
density counts both banks. The Hilbert slots for div X and X tensor
the section may be different isometric realizations of L². -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B}

structure Pole (S B : Type) where
  r : S → ℝ
  d : B → ℝ
  diameter : ∀ x, 0 ≤ r x ∧ r x ≤ 1
  inside : ∀ y, 1/100 ≤ d y

omit [MeasurableSpace S] [MeasurableSpace B] in
theorem Pole.bounds (a : Pole S B) (x : S) :
    (2*cosh (a.r x))^2 ≤ 4^2 ∧ sinh (a.r x)^2 ≤ 2^2 := by
  have u : exp (a.r x) ≤ 3 := (exp_le_exp.mpr (a.diameter x).2).trans
    (by linarith only [exp_one_lt_d9])
  have v : exp (-a.r x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (a.diameter x).1)
  have h : cosh (a.r x) ≤ 2 := by rw [cosh_eq]; linarith
  exact ⟨pow_le_pow_left₀ (mul_nonneg (by norm_num) (cosh_pos _).le) (by linarith) _,
    pow_le_pow_left₀ (sinh_nonneg_iff.mpr (a.diameter x).1)
      (by rw [sinh_eq]; linarith only [u,exp_pos (-a.r x)]) _⟩

structure Divergence (μ : Measure S) (ν : Measure B) (a : Pole S B) (u g p : H) where
  div : H
  tensor : H
  A : S → ℝ
  Bdy : B → ℝ
  A0 : ∀ᵐ x ∂μ, 0 ≤ A x
  B0 : ∀ᵐ y ∂ν, 0 ≤ Bdy y
  iA : Integrable A μ
  iB : Integrable Bdy ν
  L2 : ‖u‖^2 = ∫ x, A x ∂μ
  edge : ‖p‖^2 = ∫ y, Bdy y ∂ν
  divL2 : ‖div‖^2 = ∫ x, (2*cosh (a.r x))^2 * A x ∂μ
  tensorL2 : ‖tensor‖^2 = ∫ x, sinh (a.r x)^2 * A x ∂μ
  traceInt : Integrable (fun y => sinh (a.d y) * Bdy y) ν
  gauss : (∫ y, sinh (a.d y) * Bdy y ∂ν) = ⟪u,div⟫ + 2*⟪g,tensor⟫

theorem integralBound (f : S → ℝ) {A : S → ℝ} (i : Integrable A μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ A x) {t : ℝ} (u : ∀ x, (f x)^2 ≤ t^2) :
    (∫ x, (f x)^2 * A x ∂μ) ≤ t^2 * ∫ x, A x ∂μ := by
  by_cases b : Integrable (fun x => (f x)^2 * A x) μ
  · rw [← integral_const_mul]
    apply integral_mono_ae b (i.const_mul _)
    filter_upwards [h] with x hx
    exact mul_le_mul_of_nonneg_right (u x) hx
  · rw [integral_undef b]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae h)

def Divergence.flux {a : Pole S B} {u g p : H} (z : Divergence μ ν a u g p) :
    Flux u g p where
  div := z.div
  tensor := z.tensor
  outward := by
    rw [← z.gauss,z.edge,← integral_const_mul]
    apply integral_mono_ae (z.iB.const_mul _) z.traceInt
    filter_upwards [z.B0] with y hy
    exact mul_le_mul_of_nonneg_right ((a.inside y).trans
      (self_le_sinh_iff.mpr (by linarith only [a.inside y]))) hy
  sizeDiv := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [z.divL2,mul_pow,z.L2]
    exact integralBound _ z.iA z.A0 (fun x => (a.bounds x).1)
  sizeTensor := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [z.tensorL2,mul_pow,z.L2]
    exact integralBound _ z.iA z.A0 (fun x => (a.bounds x).2)

#print axioms Divergence.flux
end Tiles
end
end Klein.Stability
