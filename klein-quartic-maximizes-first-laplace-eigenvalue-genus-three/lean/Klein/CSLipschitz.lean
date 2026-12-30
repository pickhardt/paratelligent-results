import CSSlope

/-! # Local Lipschitz estimates on a compact metric space

Cover the diagonal of the product by squares with a common local constant.
Away from the diagonal, continuity gives a strict estimate near each pair.
Compactness of the product lets us take a single constant.
-/
namespace Klein.Hexagonal
open Set Filter Topology
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem global_lipschitz {X : Type} [MetricSpace X] [CompactSpace X] {f : X → ℝ}
    (h : LocallyLipschitz f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  let P (s : Set (X × X)) :=
    ∃ k : ℝ, ∀ p ∈ s, dist (f p.1) (f p.2) ≤ k * dist p.1 p.2
  have bound : P univ := by
    apply isCompact_univ.induction_on (p := P)
    · exact ⟨0, fun _ h => False.elim h⟩
    · rintro s t a ⟨k,b⟩
      exact ⟨k,fun x hx => b x (a hx)⟩
    · rintro s t ⟨k,a⟩ ⟨m,b⟩
      refine ⟨max k m, fun p hp => ?_⟩
      rcases hp with l|r
      · exact (a _ l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · exact (b _ r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · rintro ⟨x,y⟩ _
      rw [nhdsWithin_univ]
      by_cases same : x = y
      · subst y
        obtain ⟨K,U,v,w⟩ := h x
        exact ⟨U ×ˢ U,prod_mem_nhds v v,K,fun _ u => w.dist_le_mul _ u.1 _ u.2⟩
      · have p := dist_pos.mpr same
        let k := dist (f x) (f y) / dist x y + 1
        have a : dist (f x) (f y) < k * dist x y := by
          unfold k
          rw [add_mul,div_mul_cancel₀ _ p.ne',one_mul]
          exact lt_add_of_pos_right _ p
        let U := {u : X × X | dist (f u.1) (f u.2) < k * dist u.1 u.2}
        have t : IsOpen U :=
          isOpen_lt ((h.continuous.comp continuous_fst).dist (h.continuous.comp continuous_snd))
            (continuous_const.mul (continuous_fst.dist continuous_snd))
        exact ⟨U,t.mem_nhds a,k,fun u hu => le_of_lt hu⟩
  obtain ⟨k,w⟩ := bound
  exact ⟨⟨max k 0,le_max_right _ _⟩, lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    (w (x,y) (mem_univ _)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩

#print axioms global_lipschitz
end
end Klein.Hexagonal
