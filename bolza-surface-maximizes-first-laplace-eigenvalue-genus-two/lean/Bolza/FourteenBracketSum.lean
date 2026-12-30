import FourteenBracketStep

/-! Evaluate the two finite alternating binomial sums. The pairs
with a factor of x cancel, including the two terms involving a₅. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
variable (p : Quintic)

theorem b_zero : b p 0 = id := by unfold b; rw [jet]

theorem sum_three (z : ℂ) :
    numerator p 3 z =
      4*c p 3 z - 24*a p 1 z*c p 2 z + 24*a p 2 z*c p 1 z := by
  norm_num [numerator, Finset.sum_range_succ,Nat.choose,a_zero,b_zero,c]
  ring

theorem sum_five (z : ℂ) :
    numerator p 5 z =
      6*c p 5 z - 90*a p 1 z*c p 4 z + 300*a p 2 z*c p 3 z -
        300*a p 3 z*c p 2 z + 90*a p 4 z*c p 1 z := by
  norm_num [numerator, Finset.sum_range_succ,Nat.choose,a_zero,b_zero,c]
  ring

#print axioms sum_three
#print axioms sum_five
end
end Bolza.Bracket

