import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Coefficients for the analytic initial value problem

The first-order system has triangular coefficient recurrences. In the
convolution estimate the number of summands cancels the divisor from
differentiation, preserving the same geometric majorant. -/
namespace Bolza.Quasi.Surface.Curv
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

private def iterate (q : ℕ → ℂ) (a b : ℂ) (m : ℕ) : ℂ × ℂ :=
  Nat.strongRecOn' (P:=fun _ => ℂ × ℂ) m fun
    | 0, _ => (a,b)
    | n+1, prev => ((prev n (by omega)).2 / (n+1 : ℂ),
      (∑ i ∈ range (n+1), q i * (prev (n-i) (by omega)).1) / (n+1 : ℂ))

theorem rec_coeff {q : ℕ → ℂ} {R : ℝ} (hr : 1 ≤ R) (hq : ∀ n, ‖q n‖ ≤ R^(n+1))
    (a b : ℂ) :
    ∃ U V : ℕ → ℂ, ∃ C : ℝ, 0 ≤ C ∧ U 0 = a ∧ V 0 = b ∧
      (∀ n : ℕ, (n+1 : ℂ) * U (n+1) = V n) ∧
      (∀ n : ℕ, (n+1 : ℂ) * V (n+1) = ∑ i ∈ Finset.range (n+1), q i * U (n-i)) ∧
      (∀ n, ‖U n‖ ≤ C*R^n) ∧ ∀ n, ‖V n‖ ≤ C*R^n := by
  let U (n : ℕ) := (iterate q a b n).1
  let V (n : ℕ) := (iterate q a b n).2
  let C : ℝ := max ‖a‖ ‖b‖
  have r : 0 < R := zero_lt_one.trans_le hr
  have c : 0 ≤ C := (norm_nonneg a).trans (le_max_left _ _)
  have init : iterate q a b 0 = (a,b) := by rw [iterate,Nat.strongRecOn'_beta]
  have u : U 0 = a := congrArg Prod.fst init
  have v : V 0 = b := congrArg Prod.snd init
  have step (n : ℕ) : iterate q a b (n+1) =
      (V n / (n+1 : ℂ), (∑ i ∈ range (n+1), q i * U (n-i)) / (n+1 : ℂ)) := by
    rw [iterate,Nat.strongRecOn'_beta]
    rfl
  have nz (n : ℕ) : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have du (n : ℕ) : (n+1 : ℂ) * U (n+1) = V n := by
    unfold U
    rw [step, mul_div_cancel₀ _ (nz n)]
  have dv (n : ℕ) : (n+1 : ℂ) * V (n+1) = ∑ i ∈ range (n+1), q i * U (n-i) := by
    unfold V
    rw [step,mul_div_cancel₀ _ (nz n)]
  have k (n : ℕ) : ‖(n+1 : ℂ)‖ = (n:ℝ) + 1 := by
    simpa using Complex.norm_natCast (n+1)
  have bounds (m : ℕ) : ‖U m‖ ≤ C*R^m ∧ ‖V m‖ ≤ C*R^m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero =>
        rw [u,v,pow_zero,mul_one]
        exact ⟨le_max_left _ _,le_max_right _ _⟩
      | succ n =>
        have pos : (0:ℝ) < n+1 := by positivity
        constructor
        · apply le_of_mul_le_mul_left _ pos
          rw [← k,← norm_mul,du,k]
          calc
            ‖V n‖ ≤ C*R^n := (ih n (by omega)).2
            _ ≤ C*R^(n+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) c
            _ ≤ _ := le_mul_of_one_le_left (by positivity) (by simp)
        · apply le_of_mul_le_mul_left _ pos
          rw [← k,← norm_mul,dv,k]
          apply (norm_sum_le _ _).trans
          calc
            _ ≤ ∑ _i ∈ range (n+1), C*R^(n+1) := by
              apply sum_le_sum
              intro i hi
              have a := mem_range.mp hi
              rw [norm_mul]
              apply (mul_le_mul (hq i) (ih (n-i) (by omega)).1 (norm_nonneg _) (by positivity)).trans
              rw [mul_left_comm,← pow_add,show i+1+(n-i) = n+1 by omega]
            _ = _ := by simp [nsmul_eq_mul]
  exact ⟨U,V,C,c,u,v,du,dv,fun n => (bounds n).1, fun n => (bounds n).2⟩

#print axioms rec_coeff
end
end Bolza.Quasi.Surface.Curv
