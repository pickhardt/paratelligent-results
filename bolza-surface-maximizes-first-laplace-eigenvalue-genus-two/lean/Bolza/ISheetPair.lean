import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.LinearCombination

/-! # The alternating pairing on an affine double cover

We use the two coordinate tangent vectors 1 and i. The order of these
vectors fixes the sign of the mixed pairing. The two sheets give a
second factor of two. No choice of branch of a square root enters the
resulting formula.
-/
namespace Bolza.Geo.SheetPair
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

abbrev Differential := ℂ → ℂ → ℂ

def root (P : ℂ → ℂ) (x : ℂ) := (P x) ^ (1/2:ℂ)

theorem root_sq (P : ℂ → ℂ) (x : ℂ) : root P x ^ 2 = P x := by
  rw [root, ← Complex.cpow_nat_mul, show ((2:ℕ):ℂ) * (1/2:ℂ) = 1 by norm_num, Complex.cpow_one]

def act (anti : Bool) (w : ℂ) := if anti then conj w else w

def alternating (anti : Bool) (f g : ℂ) :=
  (f * 1) * act anti (g * I) - (f * I) * act anti (g * 1)

def density (P : ℂ → ℂ) (f g : Differential) (anti : Bool) (x : ℂ) :=
  alternating anti (f x (root P x)) (g x (root P x)) +
  alternating anti (f x (-root P x)) (g x (-root P x))

def form (f : ℂ → ℂ) : Differential := fun x y => f x / y

def mass (P f : ℂ → ℂ) (x : ℂ) := ‖f x‖^2 / ‖P x‖

theorem zero (P : ℂ → ℂ) (f g : Differential) (x : ℂ) :
    density P f g false x = 0 := by
  simp only [density,alternating,act,Bool.false_eq_true,if_false]
  ring

theorem mix (f g : ℂ) : alternating true f g = -2 * I * (f * conj g) := by
  simp [alternating, act]
  ring

theorem diagonal (P f : ℂ → ℂ) (x : ℂ) :
    density P (form f) (form f) true x = -4 * I * (mass P f x : ℂ) := by
  have n := congrArg norm (root_sq P x)
  rw [norm_pow] at n
  simp only [density,form,mix,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_div,
    norm_neg,div_pow,n,mass]
  ring

theorem mass_integrable (P f : ℂ → ℂ)
    (h : Integrable (density P (form f) (form f) true)) : Integrable (mass P f) := by
  have e : (fun x => (-1/4:ℝ) * (density P (form f) (form f) true x).im) = mass P f := by
    funext x
    rw [diagonal]
    simp
    ring
  rw [← e]
  exact h.im.const_mul _

theorem norm_formula (P f : ℂ → ℂ) :
    (∫ x, density P (form f) (form f) true x) =
      -4 * I * ((∫ x, mass P f x : ℝ) : ℂ) := by
  simp_rw [diagonal,integral_const_mul,integral_complex_ofReal]

#print axioms norm_formula
end
end Bolza.Geo.SheetPair
