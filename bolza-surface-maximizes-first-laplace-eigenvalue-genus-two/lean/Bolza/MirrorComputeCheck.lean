import MirrorComputeDefs

namespace Bolza.Mirror
theorem accepted : checkAll inputB = true := by native_decide
#print axioms accepted
end Bolza.Mirror

/-! Absolute discrepancy budgets over the complete rectangle of retained
Taylor indices. An allowance of four units of 10^-18 is left for the
tails in each family. -/
namespace Bolza.Mirror

theorem certified {j : ℕ} (hj : j < 4) :
    Caps j 0 3 4 210 ∧ Caps j 3 4 10 600 ∧ Caps j 7 2 10 600 := by
  apply disk_sound
  have h := accepted
  simp only [checkAll, Task.spawn, Bool.and_eq_true] at h
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with e|e|e|e <;> subst j
  · exact h.2
  · exact h.1.2
  · exact h.1.1.2
  · exact h.1.1.1

#print axioms certified
end Bolza.Mirror
