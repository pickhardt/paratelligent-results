import FourteenBracketLocal
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Once P²S has been shown to be a polynomial of degree at most eight,
the two principal-part conditions determine the accessory term.
The value at infinity fixes the leading coefficient. Comparison in the
next three degrees gives the quotient, and the five finite branch values
annihilate the remaining quartic. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

private theorem vanish0 (a : ℂ) (r : Fin 1 → ℂ) (_ : Function.Injective r)
    (h : ∀ _ : Fin 1, a = 0) (_ : ℂ) : a = 0 := h 0

private theorem vanish1 (a0 a1 : ℂ) (r : Fin 2 → ℂ) (hr : Function.Injective r)
    (h : ∀ i, a0 + a1 * (r i) = 0)
    (x : ℂ) : a0 + a1 * x = 0 := by
  let b0 := a1
  have e (z : ℂ) : a0 + a1 * z =
      (z - r 0) * (b0) := by
    unfold b0
    linear_combination h 0
  have g (i : Fin 1) : b0 = 0 := by
    have hi := h i.succ
    rw [e] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))
  rw [e,vanish0 b0 (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) g x,mul_zero]

private theorem vanish2 (a0 a1 a2 : ℂ) (r : Fin 3 → ℂ) (hr : Function.Injective r)
    (h : ∀ i, a0 + a1 * (r i) + a2 * (r i)^2 = 0)
    (x : ℂ) : a0 + a1 * x + a2 * x^2 = 0 := by
  let b0 := a1 + a2 * (r 0)
  let b1 := a2
  have e (z : ℂ) : a0 + a1 * z + a2 * z^2 =
      (z - r 0) * (b0 + b1 * z) := by
    unfold b0 b1
    linear_combination h 0
  have g (i : Fin 2) : b0 + b1 * (r i.succ) = 0 := by
    have hi := h i.succ
    rw [e] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))
  rw [e,vanish1 b0 b1 (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) g x,mul_zero]

private theorem vanish3 (a0 a1 a2 a3 : ℂ) (r : Fin 4 → ℂ) (hr : Function.Injective r)
    (h : ∀ i, a0 + a1 * (r i) + a2 * (r i)^2 + a3 * (r i)^3 = 0)
    (x : ℂ) : a0 + a1 * x + a2 * x^2 + a3 * x^3 = 0 := by
  let b0 := a1 + a2 * (r 0) + a3 * (r 0)^2
  let b1 := a2 + a3 * (r 0)
  let b2 := a3
  have e (z : ℂ) : a0 + a1 * z + a2 * z^2 + a3 * z^3 =
      (z - r 0) * (b0 + b1 * z + b2 * z^2) := by
    unfold b0 b1 b2
    linear_combination h 0
  have g (i : Fin 3) : b0 + b1 * (r i.succ) + b2 * (r i.succ)^2 = 0 := by
    have hi := h i.succ
    rw [e] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))
  rw [e,vanish2 b0 b1 b2 (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) g x,mul_zero]

private theorem vanish4 (a0 a1 a2 a3 a4 : ℂ) (r : Fin 5 → ℂ) (hr : Function.Injective r)
    (h : ∀ i, a0 + a1 * (r i) + a2 * (r i)^2 + a3 * (r i)^3 + a4 * (r i)^4 = 0)
    (x : ℂ) : a0 + a1 * x + a2 * x^2 + a3 * x^3 + a4 * x^4 = 0 := by
  let b0 := a1 + a2 * (r 0) + a3 * (r 0)^2 + a4 * (r 0)^3
  let b1 := a2 + a3 * (r 0) + a4 * (r 0)^2
  let b2 := a3 + a4 * (r 0)
  let b3 := a4
  have e (z : ℂ) : a0 + a1 * z + a2 * z^2 + a3 * z^3 + a4 * z^4 =
      (z - r 0) * (b0 + b1 * z + b2 * z^2 + b3 * z^3) := by
    unfold b0 b1 b2 b3
    linear_combination h 0
  have g (i : Fin 4) : b0 + b1 * (r i.succ) + b2 * (r i.succ)^2 + b3 * (r i.succ)^3 = 0 := by
    have hi := h i.succ
    rw [e] at hi
    exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))
  rw [e,vanish3 b0 b1 b2 b3 (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) g x,mul_zero]

theorem accessory (p : Quintic) (T : Polynomial ℂ)
    (hT : T.natDegree ≤ 8) (h8 : T.coeff 8 = (3/8 : ℂ))
    (r : Fin 5 → ℂ) (hr : Function.Injective r)
    (hp : ∀ i, p.eval (r i) = 0)
    (hS : ∀ i, T.eval (r i) = (3/8:ℂ) * p1 p (r i)^2) :
    ∃ σ τ υ : ℂ, ∀ z : ℂ, T.eval z = kernel {p with σ := σ, τ := τ, υ := υ} z := by
  let σ := T.coeff 7
  let τ := T.coeff 6 + 9*p.b/20
  let υ := T.coeff 5 - p.b*σ + 12*p.c/5
  let a₀ := T.coeff 0 - (-9*p.c*p.e/10 + 3*p.d^2/8 + p.e*υ)
  let a₁ := T.coeff 1 - (-27*p.b*p.e/10 + 3*p.c*p.d/5 + p.d*υ + p.e*τ)
  let a₂ := T.coeff 2 - (-9*p.b*p.d/20 + 3*p.c^2/5 + p.c*υ + p.d*τ + p.e*σ)
  let a₃ := T.coeff 3 - (9*p.b*p.c/10 + p.b*υ + p.c*τ + p.d*σ - 9*p.e)
  let a₄ := T.coeff 4 - (27*p.b^2/40 + p.b*τ + p.c*σ - 21*p.d/4)
  let p' := {p with σ := σ, τ := τ, υ := υ}
  have diff (z : ℂ) : T.eval z - kernel p' z =
      a₀ + a₁*z + a₂*z^2 + a₃*z^3 + a₄*z^4 := by
    rw [Polynomial.eval_eq_sum_range' (show T.natDegree < 9 by omega) z]
    norm_num [Finset.sum_range_succ,h8,kernel,p1,p2,q,Quintic.eval,p',
      a₀,a₁,a₂,a₃,a₄,υ,τ,σ]
    ring
  have roots (i : Fin 5) : a₀ + a₁*(r i) + a₂*(r i)^2 + a₃*(r i)^3 + a₄*(r i)^4 = 0 := by
    rw [← diff, hS]
    unfold kernel
    rw [show p'.eval (r i) = 0 from hp i]
    change (3/8:ℂ) * p1 p (r i)^2 -
      (3/8 * (p1 p (r i)^2 - 6/5 * p2 p (r i) * 0) + q p' (r i)*0) = 0
    ring
  refine ⟨σ, τ, υ, fun z => sub_eq_zero.mp ?_⟩
  change T.eval z - kernel p' z = 0
  rw [diff]
  exact vanish4 a₀ a₁ a₂ a₃ a₄ r hr roots z

#print axioms accessory
end
end Bolza.Bracket
