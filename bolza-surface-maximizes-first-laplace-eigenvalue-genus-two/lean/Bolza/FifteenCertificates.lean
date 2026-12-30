import FifteenTransform
import FifteenLimit
import FifteenVarianceQ
import FifteenVarianceT
import FifteenBallQ
import FifteenBallT

/-! # The two integrated Bolza certificates from individual crossing equations

The coefficient checks below identify both functions on the entire
real line. In particular the atom at 0 is evaluated by the very same
polynomial as the positive part of the spectrum.
-/
namespace Bolza.Crossing
open Signs MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem variance_dual : varianceC.map (fun z => 2*z) = dual varianceQW varianceTW :=
  by decide +kernel
theorem ball_dual : ballC.map (fun z => 2*z) = dual ballQW ballTW :=
  by decide +kernel

variable {H σ Q T : ℕ → ℝ} {d h g f : ℝ} {μ ν : Measure ℝ}

theorem Equations.variance (e : Equations F H d μ ν) :
    IdentityAt H (fun p => ∫ x, p x ∂μ) (fun p => ∫ x, p x ∂ν) 3.83888
      varianceQ varianceT varianceQmul varianceTmul varianceConst varianceC :=
  e.identityAt (q := varianceQW) (t := varianceTW)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (compare varianceQ_exact varianceQ_combine varianceQ_shift)
    (compare varianceT_exact varianceT_combine varianceT_shift)
    (constant varianceQ_shift (by decide +kernel)) variance_dual

theorem Equations.ball (e : Equations F H d μ ν) :
    IdentityAt H (fun p => ∫ x, p x ∂μ) (fun p => ∫ x, p x ∂ν) 3.838886
      ballQ ballT ballQmul ballTmul ballConst ballC :=
  e.identityAt (q := ballQW) (t := ballTW)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (compare ballQ_exact ballQ_combine ballQ_shift)
    (compare ballT_exact ballT_combine ballT_shift)
    (constant ballQ_shift (by decide +kernel)) ball_dual

theorem Equations.spectral (e : Equations F H d μ ν) (h₀ : H 0 = h)
    (h₃ : H 3 = (g/42)^2) (h₅ : H 5 = (f/2970)^2) : Spectral d h g f :=
  ⟨H,_,_,h₀,h₃,h₅,e.nonneg,e.posQ,e.posT,e.variance,e.ball⟩

theorem Ordered.spectral (a : Ordered F H d σ Q T) (h₀ : H 0 = h)
    (h₃ : H 3 = (g/42)^2) (h₅ : H 5 = (f/2970)^2) : Spectral d h g f :=
  a.moments.spectral h₀ h₃ h₅

theorem Ordered.bounds (a : Ordered F H d σ Q T) (high : 3.838886 ≤ d)
    (h₃ : H 3 = (g/42)^2) (h₅ : H 5 = (f/2970)^2) :
    6*H 0-4 < 0.00554 ∧ g < 0.104 ∧ f < 7.82 := by
  obtain ⟨w,v,z⟩ := concrete high (a.spectral rfl h₃ h₅)
  exact crossing w v z

#print axioms Equations.variance
#print axioms Equations.ball
#print axioms Ordered.spectral
#print axioms Ordered.bounds
end Bolza.Crossing
