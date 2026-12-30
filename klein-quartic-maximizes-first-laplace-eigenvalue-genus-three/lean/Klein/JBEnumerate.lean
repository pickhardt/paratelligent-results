import JBSeries
/-! Group the ordered list of 79 modes by unsigned degree,
then pair corresponding positive and negative frequencies. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000


theorem location : ∀ n : Fin 69,
    modes[firstMode n.val]?.getD (0,false) = (n.val,false) ∧
    (n.val%7 = 0 → modes[firstMode n.val+1]?.getD (0,false) = (n.val,true)) := by
  decide +kernel

theorem firstSum (f : ℕ → Vec) (n : ℕ) :
    (∑ i ∈ range (firstMode n), f i) =
    ∑ j ∈ range n, (f (firstMode j) + if j%7=0 then f (firstMode j+1) else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n%7=0
    · rw [show firstMode (n+1) = firstMode n+1+1 by unfold firstMode; omega,
        sum_range_succ,sum_range_succ,sum_range_succ,ih,if_pos h,add_assoc]
    · rw [show firstMode (n+1) = firstMode n+1 by unfold firstMode; omega,
        sum_range_succ,sum_range_succ,ih,if_neg h,add_zero]

theorem centered (f : ℕ → Vec) :
    (∑ i ∈ range 137, f i) =
    f 68 + ∑ n ∈ range 68, (f (68+(n+1)) + f (68-(n+1))) := by
  rw [show 137 = 68+(68+1) by rfl,sum_range_add,sum_range_succ' (fun n => f (68+n)) 68,
    ← sum_range_reflect f 68,sum_add_distrib]
  have e (n : ℕ) : 68 - 1 - n = 68 - (n+1) := by omega
  simp only [e]
  abel

theorem equalSums (f g : ℕ → Vec)
    (h0 : f 0 + f 1 = g 68)
    (h : ∀ n, 1 ≤ n → n ≤ 68 → f (firstMode n) +
      (if n%7=0 then f (firstMode n+1) else 0) = g (68+n)+g (68-n)) :
    (∑ i ∈ range 79, f i) = ∑ j ∈ range 137, g j := by
  rw [show 79 = firstMode 69 by rfl,firstSum,show 69=68+1 by rfl,
    sum_range_succ',centered,add_comm]
  apply congrArg₂ (·+·)
  · exact h0
  apply sum_congr rfl
  intro i hi
  exact h _ (by omega) (by have := mem_range.mp hi; omega)
#print axioms equalSums
end
end Klein.Stability.Tiles
