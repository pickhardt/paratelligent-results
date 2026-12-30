import EighteenModesMirror
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Differentiability of the mirror discrepancy

The conjugated terms are real differentiable. Only the two Möbius
denominators need a restriction on the chart point. -/
namespace Bolza.Mirror
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

private theorem block_diff (lam : ℤ) (r : Option ℕ) (n : ℕ)
    (L : List (ℕ × ℤ)) (z : ℂ) :
    DifferentiableAt ℝ (fun w => (L.map (blockValue lam r n w)).sum) z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((differentiableAt_id'.pow (n+a.1)).const_mul _).add ih

private theorem complex_diff (i : ℕ) (z : ℂ) :
    DifferentiableAt ℝ (complexPart i) z := by
  refine DifferentiableAt.sum (u := Finset.range 25)
    (A := fun n w => mode i n w * star (w ^ n)) ?_
  intro n _
  have hm : DifferentiableAt ℝ (mode i n) z :=
    block_diff (input i).1 (input i).2.1 n (input i).2.2 z
  exact hm.mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
    (differentiableAt_id'.pow n))

theorem channel_diff (i : ℕ) (z : ℂ) : DifferentiableAt ℝ (channel i) z :=
  (complex_diff i z).add (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
    (complex_diff i z))

theorem mobius_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℝ mobius z := by
  have h : DifferentiableAt ℂ mobius z :=
    (differentiableAt_id'.const_add (p:ℂ)).div
      ((differentiableAt_id'.const_mul (p:ℂ)).const_add 1) (denom_ne hz)
  exact h.restrictScalars ℝ

private theorem rotated_diff (f : ℕ → ℂ → ℂ) (z : ℂ)
    (h : ∀ q, DifferentiableAt ℝ (f q) z) (i : ℕ) :
    DifferentiableAt ℝ (fun w => rotated (fun q => f q w) i) z := by
  match i with
  | 0 => exact (h 2).neg
  | 1 => exact h 1
  | 2 => exact (h 0).neg
  | 3 => exact ((h 3).const_mul ct).add ((h 5).const_mul st)
  | 4 => exact ((h 4).const_mul st).add ((h 6).const_mul ct)
  | 5 => exact ((h 3).const_mul st).sub ((h 5).const_mul ct)
  | 6 => exact ((h 4).const_mul ct).sub ((h 6).const_mul st)
  | 7 => exact ((h 7).const_mul half).neg.add ((h 8).const_mul third)
  | _+8 => exact ((h 7).const_mul third).add ((h 8).const_mul half)

theorem error_diff (i : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℝ (error i) z := by
  have h : DifferentiableAt ℝ (fun w : ℂ => -star w) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.neg
  have hr : ‖-star z‖ < 1 := by simpa using hz
  have d := (mobius_diff hr).comp z h
  exact ((channel_diff i _).comp z (mobius_diff hz)).sub
    (rotated_diff (fun q w => channel q (mobius (-star w))) z
      (fun q => (channel_diff q _).comp z d) i)
end
end Bolza.Mirror

namespace Bolza.Quasi.Lens
open Bolza.Mirror

theorem transition_diff (x : Transition ℝ) (t : Radial.Family) :
    DifferentiableAt ℝ (transition x t) x.point := by
  refine DifferentiableAt.sum (u := Finset.range t.entries.length)
    (A := fun q w => (error (offset t + q) w).re • x.axes q) ?_
  intro q _
  exact (Complex.reCLM.differentiableAt.comp x.point
    (error_diff (offset t + q) x.interior)).smul_const (x.axes q)

#print axioms transition_diff
end Bolza.Quasi.Lens
