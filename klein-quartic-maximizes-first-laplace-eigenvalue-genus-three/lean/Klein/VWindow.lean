import JBBasis

/-! # The scalar spectral windows

The counting bounds refer to scalar eigenvalues indexed with multiplicity.
Six copies of the first positive level exclude the lower window. A second
distinct positive level in the next window would give twelve indices there. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

/-- Ordered scalar spectrum and the multiplicity and counting bounds
used in the Fortier Bourque–Petri argument. -/
structure ScalarSpectrum (g : ℝ) where
  eigen : ℕ → ℝ
  monotone : Monotone eigen
  zero : eigen 0 = 0
  one : eigen 1 = g
  lower : 0.71 < g
  upper : g ≤ 2 * (4 - Real.sqrt 7)
  multiplicity : ∀ j, 0 < eigen j → eigen j ≤ 7.85 →
    ∃ s : Finset ℕ, 6 ≤ s.card ∧ ∀ i ∈ s, eigen i = eigen j
  low : ∀ s : Finset ℕ, (∀ i ∈ s, eigen i ∈ Set.Icc (0.71:ℝ) 2.575) → s.card < 6
  middle : ∀ s : Finset ℕ, (∀ i ∈ s, eigen i ∈ Set.Icc (2.575:ℝ) 5.5) → s.card < 12

namespace ScalarSpectrum
variable {g : ℝ} (a : ScalarSpectrum g)
include a

theorem upper_bound : g < 2.71 := by
  apply a.upper.trans_lt
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7),Real.sqrt_nonneg 7]

theorem first_indices : ∃ s : Finset ℕ, 6 ≤ s.card ∧ ∀ i ∈ s, a.eigen i = g := by
  obtain ⟨s,n,e⟩ := a.multiplicity 1 (by rw [a.one]; linarith only [a.lower])
    (by rw [a.one]; linarith only [a.upper_bound])
  exact ⟨s,n,fun i hi => (e i hi).trans a.one⟩

theorem first : 2.575 < g ∧ g < 2.71 := by
  refine ⟨?_,a.upper_bound⟩
  by_contra! h
  obtain ⟨s,n,e⟩ := a.first_indices
  exact not_lt_of_ge n (a.low s (fun i hi => by rw [e i hi]; exact ⟨a.lower.le,h⟩))

theorem levels (j : ℕ) : a.eigen j = 0 ∨ a.eigen j = g ∨ 5.5 ≤ a.eigen j := by
  by_cases z : j = 0
  · exact Or.inl (z ▸ a.zero)
  right
  by_cases eq : a.eigen j = g
  · exact Or.inl eq
  right
  by_contra! h
  have m : g ≤ a.eigen j := a.one.ge.trans (a.monotone (Nat.one_le_iff_ne_zero.mpr z))
  obtain ⟨s,ns,es⟩ := a.first_indices
  obtain ⟨t,nt,et⟩ := a.multiplicity j (by linarith only [m,a.lower]) (by linarith only [h])
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun i hs ht =>
    eq ((et i ht).symm.trans (es i hs))
  have count := a.middle (s ∪ t) (by
    intro i hi
    rcases Finset.mem_union.mp hi with hs | ht
    · rw [es i hs]
      exact ⟨a.first.1.le,by linarith only [a.upper_bound]⟩
    · rw [et i ht]
      exact ⟨a.first.1.le.trans m,h.le⟩)
  rw [Finset.card_union_of_disjoint dis] at count
  omega

#print axioms first
#print axioms levels
end ScalarSpectrum
end
end Klein.Stability.Tiles.Triangulation.Standard
