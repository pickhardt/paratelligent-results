import EighteenSlope

/-! # A smaller region for the second-order comparison

The linear estimate meets the quadratic estimate before the old
cutoff. Keeping this improvement also reduces the fourth order loss. -/
namespace Bolza.Paired
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000

def newLoss := 19.7125 + massError - 2.981^2*trialCost

theorem improved {d m x y t T a : ℝ} (ht : 0 ≤ t) (hb : t ≤ T) (hT : T ≤ 0.04)
    (hx : 0 ≤ x) (small : x < 2.981*t^2) (norm : t^2 = x^2 + y^2)
    (lo : 1-0.287*t^2 ≤ m) (hi : m*(1-0.287*t^2) ≤ 1+0.37*t^2)
    (bound : d*m ≤ trialCost*y^2 + (0.595+0.00586+0.060015)*t^2 + (19.7125+massError)*t^4)
    (ha : 0 ≤ a) (budget : a*(1+0.37*T^2) ≤ (gain-newLoss*T^2)*(1-0.287*T^2)) :
    d ≤ -a*t^2 := by
  have le := pow_le_pow_left₀ ht hb 2
  have h2 := pow_le_pow_left₀ (ht.trans hb) hT 2
  have pos : 0 < m := by linarith only [lo,le,h2]
  have k : m*(1-0.287*T^2) ≤ 1+0.37*T^2 := by
    linarith only [hi,le,mul_le_mul_of_nonneg_left le pos.le]
  have z : a*m ≤ gain-newLoss*T^2 := by
    apply le_of_mul_le_mul_right _ (by linarith only [h2] : 0 < 1-0.287*T^2)
    linarith only [budget,mul_le_mul_of_nonneg_left k ha]
  have yb : t^2-2.981^2*t^4 ≤ y^2 := by
    linarith only [norm,pow_le_pow_left₀ hx small.le 2]
  have g : d*m ≤ -(gain-newLoss*t^2)*t^2 := by
    have q : trialCost ≤ 0 := by norm_num [trialCost,gamma]
    unfold gain newLoss
    linarith only [bound,mul_le_mul_of_nonpos_left yb q]
  have nl : 0 ≤ newLoss := by norm_num [newLoss,massError,trialCost,gamma]
  apply le_of_mul_le_mul_right _ pos
  linarith only [g,mul_le_mul_of_nonneg_right z (sq_nonneg t),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le nl) (sq_nonneg t)]

theorem local_budget :
    0.0648*(1+0.37*0.032845^2) ≤ (gain-newLoss*0.032845^2)*(1-0.287*0.032845^2) := by
  norm_num [gain,newLoss,trialCost,gamma,massError]

theorem full_budget :
    0.04335*(1+0.37*0.04^2) ≤ (gain-newLoss*0.04^2)*(1-0.287*0.04^2) := by
  norm_num [gain,newLoss,trialCost,gamma,massError]

#print axioms improved
#print axioms local_budget
#print axioms full_budget
end
end Bolza.Paired
