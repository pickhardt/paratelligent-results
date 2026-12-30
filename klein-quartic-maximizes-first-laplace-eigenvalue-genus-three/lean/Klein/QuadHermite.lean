import QuadRaw
import QuadRows

/-!
# Hermite identities for the three trace tests

We use the physicists' Hermite polynomials. The recurrence below is the
definition of the basis for this calculation. In even degree 2j the Fourier
sign is (-1)^j. We check the two expansions independently for each row,
without importing a numerical change-of-basis matrix.
-/
namespace Klein.Quad
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- Coefficient lists for Hₙ and Hₙ₊₁. One trailing zero in each list makes
the length in even degree match the padded list from `even`. -/
private def pairH : ℕ → Poly × Poly
  | 0 => ([1,0],[0,2,0])
  | n+1 =>
    let t := pairH n
    (t.2, plus (0::sc 2 t.2) (sc (-2*((n:ℤ)+1)) t.1))

noncomputable def hermite (n : ℕ) (x : ℝ) : ℝ := ev (pairH n).1 x

@[simp] theorem hermite_zero (x : ℝ) : hermite 0 x = 1 := by
  simp [hermite,pairH,ev]

@[simp] theorem hermite_one (x : ℝ) : hermite 1 x = 2*x := by
  simp [hermite,pairH,ev,mul_comm]

theorem hermite_recurrence (n : ℕ) (x : ℝ) :
    hermite (n+2) x = 2*x*hermite (n+1) x - 2*((n:ℝ)+1)*hermite n x := by
  simp only [hermite,pairH,evalPlus,ev,evalSc]
  push_cast
  ring

private def expansion (s : ℤ) (raw : Poly) : ℕ → Poly
  | 0 => []
  | n+1 => plus (expansion s raw n) (sc (s^n*raw[n]!) (pairH (2*n)).1)

private theorem eval_expansion (s : ℤ) (raw : Poly) (m : ℕ) (x : ℝ) :
    ev (expansion s raw m) x =
      ∑ j ∈ range m, (s:ℝ)^j * (raw[j]! : ℝ) * hermite (2*j) x := by
  induction m with
  | zero => simp [expansion,ev]
  | succ m ih =>
    rw [expansion,evalPlus,ih,evalSc,sum_range_succ]
    push_cast
    rfl

theorem change_of_basis (p raw : Poly) (D rawD s : ℤ) (x : ℝ)
    (hp : D ≠ 0) (hr : rawD ≠ 0)
    (e : sc rawD (even p) = sc D (expansion s raw 16)) :
    ev p (x^2) / D =
      (∑ j ∈ range 16, (s:ℝ)^j * (raw[j]! : ℝ) * hermite (2*j) x) / rawD := by
  have h := congrArg (fun t => ev t x) e
  simp only [evalSc, evalEven, eval_expansion] at h
  rw [div_eq_div_iff (by exact_mod_cast hp) (by exact_mod_cast hr)]
  linear_combination h

theorem hermite409 (x : ℝ) :
    ev p409 (x^2) / D409 =
      (∑ j ∈ range 16, (raw409[j]! : ℝ) * hermite (2*j) x) / rawD409 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis p409 raw409 D409 rawD409 1 x (by decide) (by decide) (by decide +kernel)

#print axioms hermite409

theorem geometricHermite409 (x : ℝ) :
    ev g409 (x^2) / gD409 =
      (∑ j ∈ range 16, (-1:ℝ)^j * (raw409[j]! : ℝ) * hermite (2*j) x) / rawD409 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis g409 raw409 gD409 rawD409 (-1) x (by decide) (by decide) (by decide +kernel)

#print axioms geometricHermite409

theorem hermite412 (x : ℝ) :
    ev p412 (x^2) / D412 =
      (∑ j ∈ range 16, (raw412[j]! : ℝ) * hermite (2*j) x) / rawD412 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis p412 raw412 D412 rawD412 1 x (by decide) (by decide) (by decide +kernel)

#print axioms hermite412

theorem geometricHermite412 (x : ℝ) :
    ev g412 (x^2) / gD412 =
      (∑ j ∈ range 16, (-1:ℝ)^j * (raw412[j]! : ℝ) * hermite (2*j) x) / rawD412 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis g412 raw412 gD412 rawD412 (-1) x (by decide) (by decide) (by decide +kernel)

#print axioms geometricHermite412

theorem hermite419 (x : ℝ) :
    ev p419 (x^2) / D419 =
      (∑ j ∈ range 16, (raw419[j]! : ℝ) * hermite (2*j) x) / rawD419 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis p419 raw419 D419 rawD419 1 x (by decide) (by decide) (by decide +kernel)

#print axioms hermite419

theorem geometricHermite419 (x : ℝ) :
    ev g419 (x^2) / gD419 =
      (∑ j ∈ range 16, (-1:ℝ)^j * (raw419[j]! : ℝ) * hermite (2*j) x) / rawD419 := by
  simpa only [Int.cast_neg, Int.cast_one, one_pow, one_mul] using
    change_of_basis g419 raw419 gD419 rawD419 (-1) x (by decide) (by decide) (by decide +kernel)

#print axioms geometricHermite419

end Klein.Quad
