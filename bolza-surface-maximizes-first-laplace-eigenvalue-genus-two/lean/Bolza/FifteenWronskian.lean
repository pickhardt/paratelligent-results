import FifteenFrame
import FourteenTensorBinary

/-! # Pointwise bracket identities on a regular chart

The order-one Wronskian of 1/y and z/y cancels the connection term.
All three odd brackets carry the same determinant after a basis change,
so even a singular change or a zero frame factor causes no division. -/

namespace Bolza.Crossing
noncomputable section
set_option maxHeartbeats 1600000

variable {Ω : Type} {u : Fin 2 → ℕ → Ω → ℂ} {p : Ω}
    {z t : ℂ} {Γ y : ℂ → ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}

theorem local_first (Γ : ℂ → ℂ) (hy : AnalyticAt ℂ y z) (hne : y z ≠ 0) :
    Bracket.localBracket Γ y 1 z = 2 / y z ^ 2 := by
  have hf : AnalyticAt ℂ (fun x => 1 / y x) z :=
    (analyticAt_const (v := (1:ℂ))).fun_div hy hne
  have hd : deriv (fun x => x / y x) z =
      1 * (1 / y z) + z * deriv (fun x => 1 / y x) z := by
    have h := ((hasDerivAt_id' z).mul hf.differentiableAt.hasDerivAt).deriv
    simpa only [Pi.mul_def, ← mul_div_assoc, mul_one] using h
  norm_num [Bracket.localBracket, Finset.sum_range_succ, Bracket.D, hd]
  ring

/-- Covariant jets of order r have weight r+1. Consequently the j-th
bracket scales by the factor of weight j+2. -/
theorem B_scale {Ω' : Type} {v : Fin 2 → ℕ → Ω' → ℂ} {q : Ω'} {n : ℕ}
    (hjet : ∀ α r, r ≤ n → u α r p = t^(r+1) * v α r q)
    (j : ℕ) (hj : j ≤ n) (α β : Fin 2) :
    B j u α β p = t^(j+2) * B j v α β q := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have e : t^(j+2) = t^(r+1) * t^(j-r+1) := by
    rw [← pow_add, show r+1+(j-r+1) = j+2 by omega]
  rw [hjet α r (hrj.trans hj), hjet β (j-r) (by omega), e]
  ring

theorem B_scaled_quintic {n : ℕ}
    (hjet : ∀ α r, r ≤ n → u α r p = t^(r+1) * reframe A (quinticJets Γ y) α r z)
    (j : ℕ) (hj : j ≤ n) (odd : Odd j) :
    B j u 0 1 p = t^(j+2) * (A.det * Bracket.localBracket Γ y j z) := by
  rw [B_scale hjet j hj, B_det j odd, B_quintic]

theorem wronskian {R : ChartTensor.Bin₂} {S : ChartTensor.Bin₄}
    (hy : AnalyticAt ℂ y z) (hne : y z ≠ 0)
    (hjet : ∀ α r, r ≤ 5 → u α r p = t^(r+1) * reframe A (quinticJets Γ y) α r z)
    (hr : R.poly (u 0 0 p) (u 1 0 p) = (t/y z)^2 * ((y z)^4 * Bracket.localBracket Γ y 3 z))
    (hs : S.poly (u 0 0 p) (u 1 0 p) = (t/y z)^4 * ((y z)^6 * Bracket.localBracket Γ y 5 z)) :
    2 * B 3 u 0 1 p = B 1 u 0 1 p * R.poly (u 0 0 p) (u 1 0 p) ∧
    2 * B 5 u 0 1 p = B 1 u 0 1 p * S.poly (u 0 0 p) (u 1 0 p) := by
  rw [hr, hs, B_scaled_quintic hjet 1 (by decide) (by decide), local_first Γ hy hne,
    B_scaled_quintic hjet 3 (by decide) (by decide), B_scaled_quintic hjet 5 (by decide) (by decide)]
  constructor <;> field_simp [hne] <;> ring

#print axioms local_first
#print axioms B_scale
#print axioms wronskian
end
end Bolza.Crossing
