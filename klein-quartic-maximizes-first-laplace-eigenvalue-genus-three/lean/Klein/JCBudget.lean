import JStress

/-! # Real and imaginary tests share a single error budget -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

def slot (i : ℕ) : I := ⟨i%8,by omega⟩
theorem sum_eight (f : I → ℝ) : (∑ i ∈ range 8, f (slot i)) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => congrArg f (show slot i.val = i by
    ext; exact Nat.mod_eq_of_lt i.isLt))

theorem scalar (z : ℂ) : ‖z.re‖^2+‖z.im‖^2 = ‖z‖^2 := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem gradient (x y : ℂ) :
    ‖realGrad x y‖^2+‖imagGrad x y‖^2 = ‖x‖^2+‖y‖^2 := by
  simp only [realGrad,imagGrad,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem components (b : Basis) (p : V) :
    ∑ i ∈ range 8, (‖(⟪b (slot i),p⟫_ℂ).re‖^2 + ‖(⟪b (slot i),p⟫_ℂ).im‖^2) = ‖p‖^2 := by
  simp_rw [scalar]
  exact (sum_eight (fun i => ‖⟪b i,p⟫_ℂ‖^2)).trans (b.sum_sq_norm_inner _)

theorem gradients (b : Basis) (p q : V) :
    ∑ i ∈ range 8, (‖realGrad ⟪b (slot i),p⟫_ℂ ⟪b (slot i),q⟫_ℂ‖^2 +
      ‖imagGrad ⟪b (slot i),p⟫_ℂ ⟪b (slot i),q⟫_ℂ‖^2) = ‖p‖^2+‖q‖^2 := by
  simp_rw [gradient]
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) ((sum_eight (fun i => ‖⟪b i,p⟫_ℂ‖^2)).trans (b.sum_sq_norm_inner _))
    ((sum_eight (fun i => ‖⟪b i,q⟫_ℂ‖^2)).trans (b.sum_sq_norm_inner _))

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {m : S → ℂ} {t : ℝ}

theorem account {E : Type} [NormedAddCommGroup E] {B L : ℝ} (w : Weight μ m t)
    (r s : ℕ → S → E) (F Y D : S → ℝ)
    (rr : ∀ i ∈ range 8, Integrable (fun x => ‖m x‖^2*‖r i x‖^2) μ)
    (ss : ∀ i ∈ range 8, Integrable (fun x => ‖m x‖^2*‖s i x‖^2) μ)
    (coord : ∀ x, ∑ i ∈ range 8, (‖r i x‖^2+‖s i x‖^2) = Y x)
    (pt : ∀ᵐ x ∂μ, F x ≤ B) (pos : ∀ x, 0 ≤ D x)
    (est : ∀ x, Y x ≤ 1.001*F x+1001*D x)
    (int : Integrable D μ) (small : (∫ x, D x ∂μ) ≤ (1/10^15:ℝ)^2)
    (budget : 1.001*B+1001*0.51^2*(1/10^15:ℝ)^2 ≤ L) :
    (∑ i ∈ range 8, (moment μ m (r i) + moment μ m (s i))) ≤ L*t^2 := by
  let f := fun i x => ‖m x‖^2*‖r i x‖^2 + ‖m x‖^2*‖s i x‖^2
  have a (i : ℕ) (hi : i ∈ range 8) : Integrable (f i) μ := (rr i hi).add (ss i hi)
  have c := w.integrable.const_mul (1.001*B)
  have d := int.const_mul (1001*(0.51*t)^2)
  have h := integral_mono_ae (integrable_finset_sum (range 8) a) (c.add'' d) (by
    filter_upwards [pt,w.bounded] with x hx hy
    change (∑ i ∈ range 8, f i x) ≤ 1.001*B*‖m x‖^2 + 1001*(0.51*t)^2*D x
    simp only [f,← mul_add,← mul_sum,coord]
    linarith only [mul_le_mul_of_nonneg_left (est x) (sq_nonneg ‖m x‖),
      mul_le_mul_of_nonneg_left hx (sq_nonneg ‖m x‖),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) (pos x)])
  rw [integral_finset_sum _ a,integral_add c d,integral_const_mul,integral_const_mul,w.size] at h
  have e : (∑ i ∈ range 8, (moment μ m (r i) + moment μ m (s i))) =
      (∑ i ∈ range 8, ∫ x, f i x ∂μ) := sum_congr rfl fun i hi =>
    (integral_add (rr i hi) (ss i hi)).symm
  rw [e]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg (0.51*t)),
    mul_le_mul_of_nonneg_right budget (sq_nonneg t)]

#print axioms account
end
end Klein.Stability.ComplexTest
