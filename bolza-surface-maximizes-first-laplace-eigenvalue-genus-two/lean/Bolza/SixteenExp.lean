import SixteenMoments
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! One bounded exponential controls all eleven even hyperbolic moments.
The high precision compensates for cancellation in the recurrence. -/
namespace Bolza.Tube
open Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

private theorem small_exp :
    2.18772458191910595687687181273744056143643635 ≤ exp 0.782862 ∧
    exp 0.782862 ≤ 2.18772458191910595687687181273744056143643636 := by
  constructor
  · refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 39)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 39 by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exponential :
    4.786138846333126950650872670190005378801765 ≤ exp R ∧
    exp R ≤ 4.786138846333126950650872670190005378801766 := by
  rw [show R = ↑(2:ℕ)*0.782862 by norm_num [R], exp_nat_mul]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) small_exp.1 2),
    le_trans (pow_le_pow_left₀ (exp_pos _).le small_exp.2 2) (by norm_num)⟩

theorem hyperbolic :
    2.288601079047572411044035736631957804744 ≤ sinh R ∧
    sinh R ≤ 2.288601079047572411044035736631957804745 ∧
    2.497537767285554539606836933558047574056 ≤ cosh R ∧
    cosh R ≤ 2.497537767285554539606836933558047574057 := by
  have a := exponential.1
  have b := exponential.2
  have h : 0.20893668823798212856280119692608976931202 ≤ 1 / exp R := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [b]
  have k : 1 / exp R ≤ 0.20893668823798212856280119692608976931203 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith only [a]
  rw [sinh_eq, cosh_eq, exp_neg, ← one_div]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,h,k]

#print axioms hyperbolic
end Bolza.Tube
