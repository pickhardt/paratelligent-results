import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passage from pointwise gluing estimates to scalar Gram coefficients.
All three integrals are taken on the surface, including the unglued
norm, which is defined piecewise on the closest-centre tiles. -/
namespace Bolza.Gluing
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Use a weighted Young inequality on the two pointwise norms. This
requires integrability only for their squares. Here d is a dimension
and A, B the component norms before and after gluing. -/
theorem norm_loss {A B d D : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ B)
    {f g : X → ℝ} (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (gf : (∫ x, f x ^ 2 ∂μ) = d * A^2)
    (gg : (∫ x, g x ^ 2 ∂μ) = d * B^2)
    (pf : ∀ x, 0 ≤ f x) (err : ∀ x, f x ≤ g x + |D|) :
    A - Real.sqrt (μ.real Set.univ) * |D| ≤ B := by
  let t := Real.sqrt (μ.real Set.univ) * |D|
  have ht : 0 ≤ t := by unfold t; positivity
  have q : μ.real Set.univ * D^2 = t^2 := by
    unfold t
    rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs]
  by_contra! bad
  change B < A - t at bad
  let b := (B + (A-t))/2
  let u := A-b
  have p : B < b := by unfold b; linarith only [bad]
  have r : t < u := by unfold u b; linarith only [bad]
  have bp := hb.trans_lt p
  have up := ht.trans_lt r
  have ap : 0 < A := by linarith only [bad,hb,ht]
  have dp : 0 < d := by linarith only [hd]
  have hu : u + b = A := by unfold u; ring
  have point (x : X) : (b*u)*(f x)^2 ≤ (A*u)*(g x)^2 + (A*b)*D^2 := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pf x) (err x) 2)
      (mul_pos bp up).le
    rw [← sq_abs D, ← hu]
    linarith only [e,sq_nonneg (u*g x-b*|D|)]
  have y : (∫ x, (b*u)*(f x)^2 ∂μ) ≤
      ∫ x, (A*u)*(g x)^2 + (A*b)*D^2 ∂μ :=
    integral_mono (hf.const_mul _) ((hg.const_mul _).add (integrable_const _)) point
  rw [integral_const_mul,integral_add (hg.const_mul (A*u)) (integrable_const _),
    integral_const_mul,integral_const,smul_eq_mul,gf,gg] at y
  have a₁ : B^2 < b^2 := by nlinarith only [hb,p,bp]
  have a₂ : μ.real Set.univ * D^2 ≤ d*u^2 := by
    rw [q]
    exact (pow_le_pow_left₀ ht r.le 2).trans (le_mul_of_one_le_left (sq_nonneg _) hd)
  have lt := mul_lt_mul_of_pos_left a₁ (show 0 < A*u*d by positivity)
  have le := mul_le_mul_of_nonneg_left a₂ (show 0 ≤ A*b by positivity)
  have eq : (A*u*d)*b^2 + A*b*(d*u^2) = (b*u)*(d*A^2) := by
    rw [← hu]; ring
  linarith only [lt,le,eq,y]

/-- A point realizing at least the mean suffices. No smoothness or
maximizer hypothesis is needed. -/
theorem mean_witness (area : 0 < μ.real Set.univ) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ x, (∫ y, f y ∂μ) ≤ μ.real Set.univ * f x := by
  let a := (∫ y, f y ∂μ) / μ.real Set.univ
  by_contra! bad
  have p (x : X) : 0 < a - f x := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ area).mpr (by rw [mul_comm]; exact bad x)
  have support : Function.support (fun x => a - f x) = Set.univ :=
    Set.eq_univ_of_forall fun x => (p x).ne'
  have hμ : 0 < μ Set.univ := by
    by_contra! h
    have z := nonpos_iff_eq_zero.mp h
    simp [Measure.real,z] at area
  have w : 0 < ∫ x, a - f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (p x).le)
      ((integrable_const a).sub hf),support]
    exact hμ
  rw [integral_sub (integrable_const a) hf,integral_const,smul_eq_mul,
    show μ.real Set.univ * a = (∫ y, f y ∂μ) from mul_div_cancel₀ _ area.ne',
    sub_self] at w
  exact (lt_irrefl _) w

#print axioms norm_loss
#print axioms mean_witness
end
end Bolza.Gluing
