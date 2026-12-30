import QuadFourier
import QuadSpectral
import QuadMono
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier normalization of the three trace tests

The change of variables from spectral parameter x to 5x/4 contributes a
factor of 4/5 to the integral. With Fourier measure dx/(2π), this gives
precisely the normalization in the geometric weights.
-/
namespace Klein.Quad
open Finset Real MeasureTheory
open Complex (I)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

private def test (p : Poly) (D : ℤ) (x : ℝ) := ev p (x^2) / D / exp (x^2/2)

private theorem expand (p raw : Poly) (D r : ℤ) (s : ℝ)
    (h : ∀ x : ℝ, ev p (x^2) / D =
      (∑ j ∈ range 16, s^j * (raw[j]! : ℝ) * hermite (2*j) x) / r) (x : ℝ) :
    (test p D x : ℂ) =
      (∑ j ∈ range 16, (s:ℂ)^j * (raw[j]! : ℂ) * psi (2*j) x) / r := by
  rw [test,h,div_eq_mul_inv _ (exp _),← exp_neg,div_mul_eq_mul_div,sum_mul]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j _
  unfold psi
  rw [show -(1/2)*x^2 = -(x^2/2) by ring]
  push_cast
  ring

private theorem integrate_sum (a : ℕ → ℂ) (t : ℝ) :
    (∫ x : ℝ, ∑ j ∈ range 16, phase t x * (a j * psi (2*j) x)) =
      (√(2*π):ℂ) * ∑ j ∈ range 16, (-1:ℂ)^j * a j * psi (2*j) t := by
  have hc : ∀ j ∈ range 16, Integrable (fun x => phase t x * (a j * psi (2*j) x)) := by
    intro j _
    simp_rw [mul_left_comm (phase t _) (a j)]
    exact (phase_psi_int (2*j) t).const_mul _
  rw [integral_finset_sum _ hc,mul_sum]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_left_comm (phase t _) (a j)]
  rw [integral_const_mul]
  unfold phase
  rw [hermite_fourier,pow_mul,neg_sq,Complex.I_sq]
  ring

private theorem unscaled (p g raw : Poly) (D d r : ℤ)
    (hp : ∀ x : ℝ, ev p (x^2) / D =
      (∑ j ∈ range 16, (raw[j]! : ℝ) * hermite (2*j) x) / r)
    (hg : ∀ x : ℝ, ev g (x^2) / d =
      (∑ j ∈ range 16, (-1:ℝ)^j * (raw[j]! : ℝ) * hermite (2*j) x) / r) (t : ℝ) :
    (∫ x : ℝ, phase t x * (test p D x : ℂ)) = (√(2*π):ℂ) * (test g d t : ℂ) := by
  have h := expand p raw D r 1 (by simpa only [one_pow,one_mul] using hp)
  simp_rw [h,expand g raw d r (-1) hg]
  simp only [Complex.ofReal_neg,Complex.ofReal_one,one_pow,one_mul,← mul_div_assoc,mul_sum]
  rw [integral_div,integrate_sum,mul_sum]

private theorem rescale (p : Poly) (D : ℤ) (t : ℝ) :
    (∫ x : ℝ, phase t x * (spectral p D (x^2+1/4) : ℂ)) =
      ((4/5:ℝ):ℂ) * ∫ y : ℝ, phase (4/5*t) y * (test p D y : ℂ) := by
  have s := Measure.integral_comp_inv_mul_left
    (fun y => phase (4/5*t) y * (test p D y : ℂ)) (4/5:ℝ)
  rw [abs_of_pos (by norm_num), Complex.real_smul] at s
  rw [← s]
  apply integral_congr_ae
  filter_upwards with x
  have hp : phase t x = phase (4/5*t) ((4/5:ℝ)⁻¹*x) := by
    unfold phase; push_cast; congr 1; ring
  rw [hp,spectral,test,show 25/16*(x^2+1/4-1/4) = ((4/5:ℝ)⁻¹*x)^2 by ring]

theorem weight_fourier (p g raw : Poly) (D d r : ℤ)
    (hp : ∀ x : ℝ, ev p (x^2) / D =
      (∑ j ∈ range 16, (raw[j]! : ℝ) * hermite (2*j) x) / r)
    (hg : ∀ x : ℝ, ev g (x^2) / d =
      (∑ j ∈ range 16, (-1:ℝ)^j * (raw[j]! : ℝ) * hermite (2*j) x) / r) (t : ℝ) :
    (weight g d t : ℂ) = (↑(t / (2*π*sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-I*t*x) * (spectral p D (x^2+1/4) : ℂ)) := by
  change _ = _ * (∫ x : ℝ, phase t x * (spectral p D (x^2+1/4) : ℂ))
  rw [rescale,unscaled p g raw D d r hp hg]
  simp only [← Complex.ofReal_mul]
  congr 1
  rw [weight,test,show (4/5*t)^2 = 16/25*t^2 by ring]
  have e : 1 / √(2*π) = √(2*π) / (2*π) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,Real.mul_self_sqrt (by positivity)]
  rw [div_eq_mul_one_div (t*(4/5)),e]
  ring

theorem fourier409 (t : ℝ) :
    (weight g409 gD409 t : ℂ) = (↑(t / (2*π*sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-I*t*x) * (spectral p409 D409 (x^2+1/4) : ℂ)) :=
  weight_fourier p409 g409 raw409 D409 gD409 rawD409
    hermite409 geometricHermite409 t

#print axioms fourier409

theorem fourier412 (t : ℝ) :
    (weight g412 gD412 t : ℂ) = (↑(t / (2*π*sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-I*t*x) * (spectral p412 D412 (x^2+1/4) : ℂ)) :=
  weight_fourier p412 g412 raw412 D412 gD412 rawD412
    hermite412 geometricHermite412 t

#print axioms fourier412

theorem fourier419 (t : ℝ) :
    (weight g419 gD419 t : ℂ) = (↑(t / (2*π*sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-I*t*x) * (spectral p419 D419 (x^2+1/4) : ℂ)) :=
  weight_fourier p419 g419 raw419 D419 gD419 rawD419
    hermite419 geometricHermite419 t

#print axioms fourier419

end
end Klein.Quad
