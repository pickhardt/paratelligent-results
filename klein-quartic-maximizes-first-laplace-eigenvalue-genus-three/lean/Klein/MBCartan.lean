import MBDisk
import Mathlib.Analysis.Complex.RealDeriv
/-! # The Codazzi coframe in a centered disk

Write s(z) = 1 − |z|². The complex coframe is 2 dz/s plus
2 s times the conjugate quadratic coefficient times d(conj z).
Holomorphicity cancels the derivatives of that coefficient in the
alternating derivative. The resulting form has exactly the same
connection as the hyperbolic disk. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


namespace Cartan
open Complex

def s (z : ℂ) := 1-z.re^2-z.im^2
def A (q : ℂ → ℂ) (z : ℂ) := 2/(s z:ℂ) + 2*(s z:ℂ)*conj (q z)
def B (q : ℂ → ℂ) (z : ℂ) := I*(2/(s z:ℂ) - 2*(s z:ℂ)*conj (q z))
def path (z v : ℂ) (t : ℝ) := z + t • v

theorem pos {z : ℂ} (h : ‖z‖ < 1) : 0 < s z := by
  have a := Complex.sq_norm z
  rw [Complex.normSq_apply] at a
  unfold s
  nlinarith only [a,norm_nonneg z,h]

theorem affine (z v : ℂ) : HasDerivAt (path z v) v 0 := by
  simpa only [path,id,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add z)

theorem scale (z v : ℂ) : HasDerivAt (s ∘ path z v)
    (-2*(z.re*v.re+z.im*v.im)) 0 := by
  have x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (affine z v)
  have y := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (affine z v)
  convert ((x.pow 2).const_sub 1).sub (y.pow 2) using 1
  simp [path]
  ring

theorem conjDerivative {z : ℂ} {q : ℂ → ℂ} (h : DifferentiableAt ℂ q z) (v : ℂ) :
    HasDerivAt (fun t => conj (q (path z v t))) (conj (deriv q z * v)) 0 := by
  have d : HasFDerivAt q (deriv q z • (1 : ℂ →L[ℝ] ℂ)) (path z v 0) := by
    rw [show path z v 0 = z by simp [path]]
    exact h.hasDerivAt.complexToReal_fderiv
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (d.comp_hasDerivAt 0 (affine z v))

variable {z : ℂ} {q : ℂ → ℂ}
theorem dx (h : DifferentiableAt ℂ q z) (l : ‖z‖ < 1) :
    HasDerivAt (B q ∘ path z 1)
      (I * (4*z.re/(s z:ℂ)^2 + 4*z.re*conj (q z) - 2*s z*conj (deriv q z))) 0 := by
  have p := (scale z 1).ofReal_comp
  have u : (s (path z 1 0):ℂ) ≠ 0 := by
    simpa only [path,zero_smul,add_zero,Complex.ofReal_ne_zero] using (pos l).ne'
  convert (((hasDerivAt_const (0:ℝ) (2:ℂ)).div p u).sub
      ((p.const_mul 2).mul (conjDerivative h 1))).const_mul I using 1
  simp [path]
  ring

theorem dy (h : DifferentiableAt ℂ q z) (l : ‖z‖ < 1) :
    HasDerivAt (A q ∘ path z I)
      (4*z.im/(s z:ℂ)^2 - 4*z.im*conj (q z) - 2*I*s z*conj (deriv q z)) 0 := by
  have p := (scale z I).ofReal_comp
  have u : (s (path z I 0):ℂ) ≠ 0 := by
    simpa only [path,zero_smul,add_zero,Complex.ofReal_ne_zero] using (pos l).ne'
  convert ((hasDerivAt_const (0:ℝ) (2:ℂ)).div p u).add
      ((p.const_mul 2).mul (conjDerivative h I)) using 1
  simp [path]
  ring

#print axioms dx
#print axioms dy
end Cartan
end
end Klein.Stability.ComplexTest
