import HTCore
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Klein.Spline
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

abbrev unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

def Quad.ev (p : Quad) (s : ℝ) := p.a + p.b*s + p.c*s^2

theorem ok {f : ℝ → ℝ} (h : Continuous f) : Integrable f unitMeasure :=
  h.continuousOn.integrableOn_compact isCompact_Icc

theorem monomial (k : ℕ) : (∫ x, x^k ∂unitMeasure) = 1 / (k+1 : ℝ) := by
  unfold unitMeasure
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp

theorem rowIntegral (a b c : ℝ) (n : ℕ) :
    (∫ x, (a+b*x+c*x^2)*x^n ∂unitMeasure) =
      a*(1/(n+1 : ℝ)) + b*(1/((↑(n+1) : ℝ)+1)) + c*(1/((↑(n+2) : ℝ)+1)) := by
  have h (x : ℝ) : (a+b*x+c*x^2)*x^n = a*x^n+b*x^(n+1)+c*x^(n+2) := by ring
  simp_rw [h]
  rw [integral_add (ok (by fun_prop)) (ok (by fun_prop)),
    integral_add (ok (by fun_prop)) (ok (by fun_prop))]
  simp only [integral_const_mul, monomial]

theorem zeroth (f : Quad) : (∫ x, f.ev x ∂unitMeasure) = (moments f).a / (60:ℝ) := by
  have h := rowIntegral f.a f.b f.c 0
  unfold Quad.ev moments
  norm_num at h ⊢
  rw [h]
  ring
theorem first (f : Quad) : (∫ x, f.ev x*x ∂unitMeasure) = (moments f).b / (60:ℝ) := by
  have h := rowIntegral f.a f.b f.c 1
  unfold Quad.ev moments
  norm_num at h ⊢
  rw [h]
  ring
theorem second (f : Quad) : (∫ x, f.ev x*x^2 ∂unitMeasure) = (moments f).c / (60:ℝ) := by
  have h := rowIntegral f.a f.b f.c 2
  unfold Quad.ev moments
  norm_num at h ⊢
  rw [h]
  ring

theorem weighted (f : Quad) (a b c : ℝ) :
    (∫ x, f.ev x*(a+b*x+c*x^2) ∂unitMeasure) =
      (a*(moments f).a+b*(moments f).b+c*(moments f).c)/60 := by
  have h (x : ℝ) : f.ev x*(a+b*x+c*x^2) = a*f.ev x+b*(f.ev x*x)+c*(f.ev x*x^2) := by ring
  simp_rw [h]
  rw [integral_add (ok (by unfold Quad.ev; fun_prop)) (ok (by unfold Quad.ev; fun_prop)),
    integral_add (ok (by unfold Quad.ev; fun_prop)) (ok (by unfold Quad.ev; fun_prop))]
  simp only [integral_const_mul, zeroth, first, second]
  ring

theorem translate1 (i : ℕ) (f : Quad) :
    (∫ x, f.ev x*(i+x) ∂unitMeasure) = (shift i f).b / (60:ℝ) := by
  have h := weighted f i 1 0
  simp only [zero_mul,one_mul,add_zero] at h
  simpa [shift] using h

theorem translate2 (i : ℕ) (f : Quad) :
    (∫ x, f.ev x*(i+x)^2 ∂unitMeasure) = (shift i f).c / (60:ℝ) := by
  have h := weighted f ((i:ℝ)*i) (2*i) 1
  rw [show (fun x : ℝ => f.ev x*(i+x)^2) =
    (fun x : ℝ => f.ev x*((i:ℝ)*i+2*i*x+1*x^2)) by funext; ring, h]
  simp [shift]
#print axioms weighted
end
end Klein.Spline
