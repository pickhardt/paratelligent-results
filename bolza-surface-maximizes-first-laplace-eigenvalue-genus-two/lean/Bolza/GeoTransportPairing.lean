import PeriodHodgeTorelli
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A cycle is stored by its values on an integral basis of H¹.
The transpose on cycle coordinates is integral. Its compatibility
with evaluation after complexification is a finite sum identity. -/
namespace Bolza.PC.MarkedCycles
open PeriodHodge MeasureTheory Set
noncomputable section
set_option maxHeartbeats 800000

def transpose (e : Change) (w : Lattice) : Lattice :=
  fun i => ∑ j : Fin 4, w j * e (Pi.single i 1) j

theorem dual (e : Change) (w : Lattice) (x : Ambient) :
    (∑ j : Fin 4, (w j : ℂ) * Change.complexify e x j) =
    ∑ i : Fin 4, (transpose e w i : ℂ) * x i := by
  change (∑ j : Fin 4, (w j : ℂ) * Change.extend e x j) = _
  simp only [Change.extend,Change.castVec,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,transpose,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Affine loops in the locus y ≠ 0. Only the projected path needs
to be C¹, since x is a local analytic coordinate on this locus. -/
structure RegularLoop (p : ℂ → ℂ) (x y : ℝ → ℂ) : Prop where
  diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ x t
  smooth : ContinuousOn (deriv x) (Icc (0:ℝ) 1)
  lift : ContinuousOn y (Icc (0:ℝ) 1)
  closedX : x 1 = x 0
  closedY : y 1 = y 0
  onCurve : ∀ t ∈ Icc (0:ℝ) 1, y t ^ 2 = p (x t)
  nonzero : ∀ t ∈ Icc (0:ℝ) 1, y t ≠ 0

def param (x y : ℝ → ℂ) (t : unitInterval) : ℂ × ℂ := (x t, y t)

/-- Data at a single curve in its own integral coordinates. A regular
form has a class of type (1,0), and its pairing with the class of any
regular affine loop is the integral of its pullback. Neither marking
transport nor a distinguished system of contours enters this premise. -/
structure DeRham (p : ℂ → ℂ) (regular : (ℂ → ℂ) → Prop) (hol : Submodule ℂ Ambient) where
  cycle : (unitInterval → ℂ × ℂ) → Lattice
  form : (ℂ → ℂ) → Ambient
  hodge : ∀ f, regular f → form f ∈ hol
  integrate : ∀ f, regular f → ∀ x y, RegularLoop p x y →
    (∑ k : Fin 4, (cycle (param x y) k : ℂ) * form f k) =
      ∫ t in Ioc (0:ℝ) 1, deriv x t * f (x t) / y t

#print axioms dual
end
end Bolza.PC.MarkedCycles
