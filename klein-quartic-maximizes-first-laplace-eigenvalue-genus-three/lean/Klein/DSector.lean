import DHalf

/-! # The local sector of a tile

A small ball about a point of the tile meets only its incident sides.
Inside this ball the inequalities of exactly these sides suffice.
-/

namespace Klein.Hexagonal
open Filter
open scoped Topology
noncomputable section
set_option Elab.async false
variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem local_supports (x : Hull) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball (develop (tile a b c) x) r,
      ∀ i, ¬ LiesOn i x → 0 < support a b c i p := by
  let o := develop (tile a b c) x
  have h : ∀ᶠ p in 𝓝 o, ∀ i, ¬ LiesOn i x → 0 < support a b c i p := by
    refine eventually_all.mpr fun i => ?_
    by_cases k : LiesOn i x
    · exact Eventually.of_forall fun _ hn => False.elim (hn k)
    have h₀ : 0 < support a b c i o :=
      lt_of_le_of_ne (support_develop_nonneg ha hb hc i x)
        (fun e => k ((support_develop_zero ha hb hc i x).mp e.symm))
    exact ((support_continuous a b c i).continuousAt.eventually
      (lt_mem_nhds h₀)).mono fun _ h' _ => h'
  exact Metric.mem_nhds_iff.mp h

theorem tile_sector (x : Hull) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball (develop (tile a b c) x) r,
      (p ∈ Set.range (develop (tile a b c)) ↔
        ∀ i, LiesOn i x → 0 ≤ support a b c i p) := by
  obtain ⟨r,hr,h⟩ := local_supports ha hb hc x
  refine ⟨r,hr,fun p hp => ?_⟩
  rw [tile_halfplanes ha hb hc]
  refine ⟨fun k i _ => k i,fun k i => ?_⟩
  by_cases hi : LiesOn i x
  · exact k i hi
  · exact (h p hp i hi).le

theorem tile_half_ball (x : Hull) (i : Fin 6)
    (hx : ∀ j, j ≠ i → ¬ LiesOn j x) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ Metric.ball (develop (tile a b c) x) R,
      0 ≤ support a b c i y → y ∈ Set.range (develop (tile a b c)) := by
  obtain ⟨r,hr,h⟩ := tile_sector ha hb hc x
  refine ⟨r,hr,fun p hp k => (h p hp).mpr fun j hj => ?_⟩
  rwa [show j = i from Classical.byContradiction fun ne => hx j ne hj]

theorem tile_wedge (x : Hull) (i j : Fin 6)
    (hx : ∀ k, k ≠ i → k ≠ j → ¬ LiesOn k x) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ Metric.ball (develop (tile a b c) x) R,
      0 ≤ support a b c i y → 0 ≤ support a b c j y →
        y ∈ Set.range (develop (tile a b c)) := by
  obtain ⟨r,hr,h⟩ := tile_sector ha hb hc x
  refine ⟨r,hr,fun p hp u v => (h p hp).mpr fun k hk => ?_⟩
  by_cases e : k = i
  · rwa [e]
  · rwa [show k = j from Classical.byContradiction fun ne => hx k e ne hk]

#print axioms tile_sector
end
end Klein.Hexagonal
