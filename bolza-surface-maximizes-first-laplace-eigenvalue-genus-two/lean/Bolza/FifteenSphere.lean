import FifteenSphereDefs
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # Spherical monomial integrals

In a unit lift (u,v) of a point of the projective line, the variable
t = |v|² is uniform on [0,1] and the relative phase is invariant under
rotations. Only functions invariant under a common change of phase
are tested. The resulting beta and orthogonality formulae hold for
every degree.
-/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

variable {Ω : Type} [MeasurableSpace Ω]

structure SphereLaw (ν : Measure Ω) (ρ : Ω → ℝ) (u v : Ω → ℂ) : Prop where
  unit : ∀ x, ‖u x‖^2 + ‖v x‖^2 = 1
  measU : Measurable u
  measV : Measurable v
  int : Integrable ρ ν
  radial : ∀ g : ℝ → ℝ, Continuous g →
    (∫ x, ρ x * g (‖v x‖^2) ∂ν) = ∫ t in (0:ℝ)..1, g t
  rotate : ∀ (g : ℂ → ℂ → ℂ), Continuous (Function.uncurry g) →
    (∀ a : ℂ, ‖a‖ = 1 → ∀ z w, g (a*z) (a*w) = g z w) →
    ∀ b : ℂ, ‖b‖ = 1 →
      (∫ x, (ρ x:ℂ) * g (u x) (b * v x) ∂ν) = ∫ x, (ρ x:ℂ) * g (u x) (v x) ∂ν

namespace SphereLaw

theorem beta (m n : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t)^m * t^n) =
      (m.factorial:ℝ) * n.factorial / (m+n+1).factorial := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, integral_pow, Nat.zero_add, Nat.factorial_zero,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  | succ m ih =>
    have e (t : ℝ) : (1-t)^(m+1) * t^n = (1-t)^m * t^n - (1-t)^m * t^(n+1) := by
      rw [pow_succ,pow_succ t]
      ring
    simp_rw [e]
    have cont (k : ℕ) : Continuous (fun t : ℝ => (1-t)^m * t^k) := by fun_prop
    rw [intervalIntegral.integral_sub ((cont n).intervalIntegrable _ _)
      ((cont (n+1)).intervalIntegrable _ _), ih n, ih (n+1),
      show m+1+n+1 = m+n+1+1 by omega, show m+(n+1)+1 = m+n+1+1 by omega,
      Nat.factorial_succ (m+n+1), Nat.factorial_succ n, Nat.factorial_succ m]
    have hm : ((m+n+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    field_simp
    ring

theorem beta_choose (D i : ℕ) (hi : i ≤ D) :
    (∫ t in (0:ℝ)..1, (1-t)^(D-i) * t^i) = 1 / (((D:ℝ)+1) * D.choose i) := by
  rw [beta, Nat.sub_add_cancel hi, Nat.factorial_succ]
  push_cast
  have d : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have b : (D.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have e : (D.choose i : ℝ) * i.factorial * (D-i).factorial = D.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp
  rw [← e]; ring

private theorem unit_star {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

private theorem scale (D i : ℕ) (hi : i ≤ D) (a z w : ℂ) :
    mono D i (a*z) (a*w) = a^D * mono D i z w := by
  unfold mono
  rw [mul_pow, mul_pow, ← Nat.sub_add_cancel hi, pow_add, Nat.sub_add_cancel hi]
  ring

private theorem invariant (D i j : ℕ) (hi : i ≤ D) (hj : j ≤ D)
    (a : ℂ) (ha : ‖a‖ = 1) (z w : ℂ) :
    mixed D i j (a*z) (a*w) = mixed D i j z w := by
  unfold mixed
  rw [scale _ _ hi, scale _ _ hj, star_mul, star_pow]
  calc
    _ = (a * star a)^D * (mono D i z w * star (mono D j z w)) := by rw [mul_pow]; ring
    _ = _ := by rw [unit_star ha, one_pow, one_mul]

private theorem mixed_cont (D i j : ℕ) :
    Continuous (Function.uncurry (mixed D i j)) := by
  unfold Function.uncurry mixed mono
  fun_prop

/-- A half-turn in the nontrivial character of weight i-j. -/
private theorem phase (i j : ℕ) (h : i ≠ j) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ b^i * star (b^j) = -1 := by
  let θ : ℝ := Real.pi / ((i:ℝ) - j)
  let b : ℂ := Complex.exp (θ * Complex.I)
  have hb : ‖b‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hn : (i:ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have angle : (i:ℂ)*(θ*Complex.I) = Real.pi*Complex.I + (j:ℂ)*(θ*Complex.I) := by
    dsimp [θ]
    push_cast
    field_simp
    ring
  have rot : b^i = -b^j := by
    unfold b
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, angle, Complex.exp_add,
      Complex.exp_pi_mul_I, neg_one_mul]
  refine ⟨b,hb,?_⟩
  rw [rot, neg_mul, unit_star (a := b^j) (by rw [norm_pow,hb,one_pow])]

variable {ν : Measure Ω} {ρ : Ω → ℝ} {u v : Ω → ℂ} (s : SphereLaw ν ρ u v)
include s

theorem mixed_integrable (D i j : ℕ) :
    Integrable (fun x => (ρ x:ℂ) * mixed D i j (u x) (v x)) ν := by
  have hm : Measurable (fun x => mixed D i j (u x) (v x)) := by
    have h (k : ℕ) : Measurable (fun x => mono D k (u x) (v x)) :=
      (s.measU.pow_const (D-k)).mul (s.measV.pow_const k)
    exact (h i).mul ((continuous_star.measurable).comp (h j))
  refine s.int.mono (s.int.ofReal.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hu : ‖u x‖ ≤ 1 := by nlinarith [s.unit x, sq_nonneg ‖v x‖]
  have hv : ‖v x‖ ≤ 1 := by nlinarith [s.unit x, sq_nonneg ‖u x‖]
  have h (k : ℕ) : ‖mono D k (u x) (v x)‖ ≤ 1 := by
    rw [mono, norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hu)
      (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv)
  rw [norm_mul, Complex.norm_real, mixed, norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (h i) (norm_nonneg _) (h j))

theorem off_diag (D i j : ℕ) (hi : i ≤ D) (hj : j ≤ D) (ne : i ≠ j) :
    (∫ x, (ρ x:ℂ) * mixed D i j (u x) (v x) ∂ν) = 0 := by
  obtain ⟨b,hb,rot⟩ := phase i j ne
  have eq (x : Ω) : (ρ x:ℂ) * mixed D i j (u x) (b*v x) =
      -((ρ x:ℂ) * mixed D i j (u x) (v x)) := by
    calc
      _ = (b^i * star (b^j)) * ((ρ x:ℂ) * mixed D i j (u x) (v x)) := by
        simp only [mixed, mono, mul_pow, star_mul]
        ring
      _ = _ := by rw [rot, neg_one_mul]
  have h := s.rotate (mixed D i j) (mixed_cont D i j) (invariant D i j hi hj) b hb
  simp_rw [eq] at h
  rw [integral_neg] at h
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h.symm)

theorem diag (D i : ℕ) (hi : i ≤ D) :
    (∫ x, (ρ x:ℂ) * mixed D i i (u x) (v x) ∂ν) = 1 / (((D:ℂ) + 1) * D.choose i) := by
  have eq (x : Ω) : (ρ x:ℂ) * mixed D i i (u x) (v x) =
      ((ρ x * ((1-‖v x‖^2)^(D-i) * (‖v x‖^2)^i) : ℝ) : ℂ) := by
    have h : 1 - ‖v x‖^2 = ‖u x‖^2 := by linarith [s.unit x]
    rw [mixed, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mono, norm_mul, norm_pow, norm_pow, mul_pow, h, Complex.ofReal_mul]
    simp only [← pow_mul, Nat.mul_comm 2, Complex.ofReal_mul]
  simp_rw [eq]
  rw [integral_complex_ofReal, s.radial (fun t => (1-t)^(D-i) * t^i) (by fun_prop), beta_choose D i hi]
  push_cast
  rfl

theorem orthogonal : Orthogonal ν ρ u v where
  int D i j _ _ := s.mixed_integrable D i j
  gram D i j hi hj := by
    split
    · next e => subst j; exact s.diag D i hi
    · next e => exact s.off_diag D i j hi hj e

#print axioms beta_choose
#print axioms orthogonal

end SphereLaw
end
end Bolza.Crossing
