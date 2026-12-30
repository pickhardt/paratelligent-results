import MarkTwist
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
namespace Klein.Mark

/-- Use a unit-period angular coordinate on the universal cover of a
cuff annulus. The two strands are parametrized by transverse position.
Translate the lifts to order their starting endpoints in one period.
At the far end r is the reference gap, which can differ from the initial
gap, and a,b are the two unknown additional turn counts. -/
def Strands (a b : ℤ) : Prop :=
  ∃ (l u : ℝ → ℝ) (r : ℝ), ContinuousOn l (Set.Icc 0 1) ∧ ContinuousOn u (Set.Icc 0 1) ∧
    0 < u 0 - l 0 ∧ u 0 - l 0 < 1 ∧ 0 < r ∧ r < 1 ∧
    u 1 - l 1 = r + a - b ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ k : ℤ, u t - l t ≠ k)

theorem Strands.between {a b : ℤ} (h : Strands a b) : Between a b := by
  obtain ⟨l,u,r,hl,hu,lo,hi,p,q,e,dis⟩ := h
  have cont : ContinuousOn (fun t => u t - l t) (Set.Icc 0 1) := hu.sub hl
  refine ⟨r,p,q,?_⟩
  rw [← e]
  constructor
  · by_contra! z
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) cont ⟨z,lo.le⟩
    exact dis t ht 0 (by simpa using eq)
  · by_contra! z
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cont ⟨hi.le,z⟩
    exact dis t ht 1 (by simpa using eq)

#print axioms Strands.between
end Klein.Mark
