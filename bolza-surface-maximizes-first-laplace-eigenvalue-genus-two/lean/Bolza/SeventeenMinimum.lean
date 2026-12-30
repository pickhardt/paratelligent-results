import GeoDiskRadius

/-! # A shortest pair of distinct lifts

Keep the first lift in a compact set and bound the displacement by
that of any known pair. Clearing denominators gives a closed condition
even in the closed unit disk. It excludes a second lift on the boundary,
since the first lift lies strictly inside. Local injectivity makes it
impossible for distinct lifts in a fiber to coalesce in the limit.
-/
namespace Bolza.Tube
open Set Filter Topology Metric Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 500000

namespace LiftMinimum

def region (K : Set ℂ) (D : ℝ) : Set (ℂ × ℂ) :=
  (K ×ˢ closedBall (0:ℂ) 1) ∩
    {x | 2 * ‖x.1 - x.2‖^2 ≤ (D-1) * ((1-‖x.1‖^2) * (1-‖x.2‖^2))}

variable {K : Set ℂ} {D : ℝ}

theorem compact (hk : IsCompact K) : IsCompact (region K D) := by
  exact (hk.prod (isCompact_closedBall (0:ℂ) 1)).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))

theorem inside {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 < 1-‖z‖^2 := by
  rw [mem_ball, dist_zero_right] at hz
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))

theorem region_iff (sub : K ⊆ ball (0:ℂ) 1) (z w : ℂ) :
    (z,w) ∈ region K D ↔ z ∈ K ∧ w ∈ ball (0:ℂ) 1 ∧ coshDist z w ≤ D := by
  constructor
  · rintro ⟨⟨hz,hw⟩,e⟩
    change 2 * ‖z-w‖^2 ≤ (D-1) * ((1-‖z‖^2) * (1-‖w‖^2)) at e
    have ha := sub hz
    have hb : w ∈ ball (0:ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right] at hw
      rw [mem_ball, dist_zero_right]
      apply lt_of_le_of_ne hw
      intro edge
      have ne : z - w ≠ 0 := sub_ne_zero.mpr (by
        intro eq
        rw [mem_ball, dist_zero_right, eq, edge] at ha
        exact lt_irrefl _ ha)
      rw [edge, one_pow, sub_self, mul_zero, mul_zero] at e
      exact (mul_pos (by norm_num : (0:ℝ) < 2) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne))).not_le e
    refine ⟨hz, hb, ?_⟩
    rwa [coshDist, ← le_sub_iff_add_le', div_le_iff₀ (mul_pos (inside ha) (inside hb))]
  · rintro ⟨hz,hw,he⟩
    rw [coshDist, ← le_sub_iff_add_le', div_le_iff₀ (mul_pos (inside (sub hz)) (inside hw))] at he
    exact ⟨⟨hz, ball_subset_closedBall hw⟩, he⟩

theorem distance_cont (sub : K ⊆ ball (0:ℂ) 1) :
    ContinuousOn (fun x : ℂ × ℂ => coshDist x.1 x.2) (region K D) := by
  unfold coshDist
  refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  rintro ⟨z,w⟩ hx
  obtain ⟨hz,hw,_⟩ := (region_iff sub z w).mp hx
  exact (mul_pos (inside (sub hz)) (inside hw)).ne'

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ℂ → X}

def pairs (p : ℂ → X) (K : Set ℂ) (D : ℝ) : Set (ℂ × ℂ) :=
  {x ∈ region K D | p x.1 = p x.2 ∧ x.1 ≠ x.2}

theorem compact_pairs (hc : ContinuousOn p (ball (0:ℂ) 1))
    (hi : ∀ z ∈ ball (0:ℂ) 1, ∃ s ∈ 𝓝 z, InjOn p s)
    (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) 1) : IsCompact (pairs p K D) := by
  have u : ContinuousOn (fun x : ℂ × ℂ => p x.1) (region K D) :=
    hc.comp continuous_fst.continuousOn (fun _ h => sub h.1.1)
  have v : ContinuousOn (fun x : ℂ × ℂ => p x.2) (region K D) :=
    hc.comp continuous_snd.continuousOn (fun x h => ((region_iff sub x.1 x.2).mp h).2.1)
  have r := (compact hk).isClosed.isClosed_eq u v
  apply (compact (D := D) hk).of_isClosed_subset _ (fun _ h => h.1)
  rw [isClosed_iff_frequently]
  intro x h
  have hx := (isClosed_iff_frequently.mp r) x (h.mono (fun _ he => ⟨he.1, he.2.1⟩))
  refine ⟨hx.1,hx.2,?_⟩
  intro eq
  obtain ⟨s,hs,inj⟩ := hi x.1 (sub hx.1.1.1)
  have h₁ : ∀ᶠ y : ℂ × ℂ in 𝓝 x, y.1 ∈ s := continuous_fst.continuousAt.eventually hs
  have h₂ : ∀ᶠ y : ℂ × ℂ in 𝓝 x, y.2 ∈ s :=
    continuous_snd.continuousAt.eventually (show s ∈ 𝓝 x.2 by rwa [← eq])
  obtain ⟨y,hy,hy₁,hy₂⟩ := (h.and_eventually (h₁.and h₂)).exists
  exact hy.2.2 (inj hy₁ hy₂ hy.2.1)

end LiftMinimum

open LiftMinimum

theorem min_pair {X : Type} [TopologicalSpace X] [T2Space X] {p : ℂ → X}
    (hc : ContinuousOn p (ball (0:ℂ) 1))
    (hi : ∀ z ∈ ball (0:ℂ) 1, ∃ s ∈ 𝓝 z, InjOn p s)
    (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) 1)
    (hne : ∃ z ∈ K, ∃ w ∈ ball (0:ℂ) 1, z ≠ w ∧ p z = p w) :
    ∃ z ∈ K, ∃ w ∈ ball (0:ℂ) 1, z ≠ w ∧ p z = p w ∧
      ∀ u ∈ K, ∀ v ∈ ball (0:ℂ) 1, u ≠ v → p u = p v → coshDist z w ≤ coshDist u v := by
  obtain ⟨z₀,hz₀,w₀,hw₀,ne₀,eq₀⟩ := hne
  let D := coshDist z₀ w₀
  have start : (z₀,w₀) ∈ pairs p K D :=
    ⟨(region_iff sub _ _).mpr ⟨hz₀,hw₀,le_rfl⟩,eq₀,ne₀⟩
  obtain ⟨⟨z,w⟩,h,hmin⟩ := (compact_pairs hc hi hk sub).exists_isMinOn ⟨_,start⟩
    ((distance_cont sub).mono (fun _ h => h.1))
  obtain ⟨hz,hw,hd⟩ := (region_iff sub z w).mp h.1
  refine ⟨z,hz,w,hw,h.2.2,h.2.1,?_⟩
  intro u hu v hv ne eq
  rcases le_total D (coshDist u v) with e|e
  · exact hd.trans e
  · have h' : (u,v) ∈ pairs p K D :=
      ⟨(region_iff sub _ _).mpr ⟨hu,hv,e⟩,eq,ne⟩
    have e' := isMinOn_iff.mp hmin (u,v) h'
    exact e'

#print axioms min_pair
end
end Bolza.Tube
