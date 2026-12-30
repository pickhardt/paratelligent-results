import Mathlib.Tactic.NormNum
import KDensityCore
import FixSqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Interval bounds for the real coefficients of the open-disk Fourier
expressions. The arguments to the convolution are real polynomials.
The complex amplitudes are kept outside it. -/
namespace Klein.KDensity
open Klein.Fix Klein.Play Klein.Column Finset
noncomputable section
set_option maxHeartbeats 1600000

def radial (n a : ℕ) : ℝ := if a < 51 then ((state n a).curr:ℝ) / (state n a).den else 0

def localCoeff (e : ℤ) (i a : ℕ) : ℝ :=
  let main := mult e i a * radial (mdeg i) a
  if e=0 ∨ a=0 then main
  else main - mult e i (a-1) * radial (mdeg i) (a-1)

def convolution (e : ℤ) (i j s : ℕ) : ℝ :=
  ∑ a ∈ range 52, if a ≤ s ∧ s-a < 52 then
    localCoeff e i a * localCoeff e j (s-a) else 0

def coeffPair (e : ℤ) (d p i : ℕ) : ℝ :=
  let j := i+7*d
  let b := shift i j
  if b ≤ p ∧ p-b ≤ 102 then convolution e i j (p-b) else 0

def momentR (d i : ℕ) (im : Bool) : ℝ :=
  (moment i (i+7*d) im : ℝ) / ((D*D:ℤ):ℝ)

def re (e : ℤ) (d p : ℕ) : ℝ :=
  (∑ i ∈ range (count d), momentR d i false * coeffPair e d p i) - offset e d p

def im (e : ℤ) (d p : ℕ) : ℝ :=
  ∑ i ∈ range (count d), momentR d i true * coeffPair e d p i

def coeffNorm (e : ℤ) (d p : ℕ) : ℝ :=
  Real.sqrt (re e d p * re e d p + im e d p * im e d p)

def harmonics (e : ℤ) (d : ℕ) : ℝ :=
  copies d * ∑ p ∈ range 171, coeffNorm e d p * (301/1000)^degree e d p

def envelope (e : ℤ) : ℝ := ∑ d ∈ range 20, harmonics e d


end
end Klein.KDensity
