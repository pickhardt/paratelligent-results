import SixteenSheets
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Gluing the injective area law

The local identities extend to a measurable injective subset of a
compact region by cutting it into disjoint measurable patches. The
Lusin–Souslin theorem gives measurability of the corresponding images.
No finiteness assumption on either measure is needed. -/
namespace Bolza.Tube
open Set Filter Topology MeasureTheory
set_option maxHeartbeats 1600000

theorem patch_area {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {μ : Measure ℂ}
    {q : ℂ → X} (hq : Continuous q)
    (law : ∀ w : ℂ, ∃ u ∈ 𝓝 w, ∀ A : Set ℂ, MeasurableSet A → A ⊆ u →
      InjOn q A → ν (q '' A) = μ A)
    (K : Set ℂ) (hK : IsCompact K) (A : Set ℂ) (hA : MeasurableSet A)
    (sub : A ⊆ K) (hi : InjOn q A) : ν (q '' A) = μ A := by
  let P := fun s : Set ℂ => ∃ v, s ⊆ v ∧ MeasurableSet v ∧
    ∀ t : Set ℂ, MeasurableSet t → t ⊆ v → InjOn q t → ν (q '' t) = μ t
  have he : P ∅ := by
    refine ⟨∅, Subset.rfl, MeasurableSet.empty, ?_⟩
    intro t _ sub' _
    simp [subset_empty_iff.mp sub']
  have hu : ∀ ⦃s t⦄, P s → P t → P (s ∪ t) := by
    rintro s t ⟨u,hs,mu,f⟩ ⟨v,ht,mv,g⟩
    refine ⟨u ∪ v, union_subset_union hs ht, mu.union mv, ?_⟩
    intro B mB hB iB
    have mi := mB.inter mu
    have md := mB.diff mu
    have sv : B \ u ⊆ v := fun _ h => (hB h.1).resolve_left h.2
    have di : Disjoint (B ∩ u) (B \ u) := disjoint_left.mpr (fun _ a b => b.2 a.2)
    have dq : Disjoint (q '' (B ∩ u)) (q '' (B \ u)) := by
      rw [disjoint_left]
      rintro x ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
      exact hz.2 ((iB hz.1 hy.1 eq).symm ▸ hy.2)
    have dm := md.image_of_continuousOn_injOn hq.continuousOn (iB.mono diff_subset)
    calc
      _ = ν (q '' (B ∩ u) ∪ q '' (B \ u)) := by rw [← image_union, inter_union_diff]
      _ = μ (B ∩ u) + μ (B \ u) := by
        rw [measure_union dq dm, f _ mi inter_subset_right (iB.mono inter_subset_left),
          g _ md sv (iB.mono diff_subset)]
      _ = μ B := by rw [← measure_union di md, inter_union_diff]
  have hn : ∀ w ∈ K, ∃ s ∈ 𝓝[K] w, P s := by
    intro w _
    obtain ⟨u,huw,h⟩ := law w
    obtain ⟨v,sub',hv,hw⟩ := mem_nhds_iff.mp huw
    exact ⟨v, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hw), v, Subset.rfl, hv.measurableSet,
      fun t mt st it => h t mt (st.trans sub') it⟩
  have h : P K := hK.induction_on he (by
    rintro s t hst ⟨v,ht,mv,f⟩
    exact ⟨v,hst.trans ht,mv,f⟩) hu hn
  obtain ⟨_,e,_,f⟩ := h
  exact f A hA (sub.trans e) hi

#print axioms patch_area
end Bolza.Tube
