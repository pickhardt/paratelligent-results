import JMPhysical

/-! # Pairing the two banks of every segment of the mirror

The adjacent tile is the right product by the side reflection.
Direct enumeration identifies the orientation-preserving
representatives and proves that each has precisely one mate. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace Gallery

open Column (G side)
def tile (b : ℕ) := Column.Trial.banks[b]?.getD (0,default)
def bank : Finset ℕ := [0,1,3,8,10,11,12,13,15,20,22,23,26,28,29,30,31,33].toFinset
def mate (b : ℕ) := b/6*6 + (5-b%6)
abbrev opposite (i j : ℕ) : Prop :=
  (tile j).1 = (tile i).1 ∧ (tile j).2 = (tile i).2.times (side (tile i).1)
def other : Finset ℕ := range 36 \ bank

theorem partition : bank ⊆ range 36 := by decide +kernel

private theorem checked : (List.range 36).all (fun i =>
    decide ((i ∈ bank ↔ (tile i).2.sign = true) ∧
    (i ∈ bank → mate i ∈ other) ∧ (i ∈ other → mate i ∈ bank) ∧ mate (mate i) = i ∧
    (tile (mate i)).1 = (tile i).1 ∧
    (tile (mate i)).2 = (tile i).2.times (side (tile i).1))) = true := by decide +kernel

theorem data (i : ℕ) (hi : i ∈ range 36) :
    (i ∈ bank ↔ (tile i).2.sign = true) ∧
    (i ∈ bank → mate i ∈ other) ∧ (i ∈ other → mate i ∈ bank) ∧ mate (mate i) = i ∧
    opposite i (mate i) :=
  of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (mem_range.mp hi)))

theorem pair (A : ℕ → ℂ) (h : ∀ i ∈ range 36, ∀ j ∈ range 36, opposite i j → A i = A j) :
    (∑ i ∈ range 36, A i) = 2 * ∑ i ∈ bank, A i := by
  have incl : other ⊆ range 36 := sdiff_subset
  have e : (∑ i ∈ bank, A i) = ∑ i ∈ other, A i :=
    sum_bij' (fun i _ => mate i) (fun i _ => mate i)
      (fun i hi => (data i (partition hi)).2.1 hi)
      (fun i hi => (data i (incl hi)).2.2.1 hi)
      (fun i hi => (data i (partition hi)).2.2.2.1)
      (fun i hi => (data i (incl hi)).2.2.2.1)
      (fun i hi => h i (partition hi) _ (incl ((data i (partition hi)).2.1 hi))
        (data i (partition hi)).2.2.2.2)
  have d : (∑ i ∈ other, A i) + (∑ i ∈ bank, A i) = ∑ i ∈ range 36, A i :=
    sum_sdiff partition
  rw [← d,← e,two_mul]

#print axioms pair
end Gallery
end
end Klein.Stability
