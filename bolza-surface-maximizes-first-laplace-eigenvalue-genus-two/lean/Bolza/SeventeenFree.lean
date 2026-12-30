import SixteenSheets
import Mathlib.Analysis.Convex.Topology

/-! # Nontrivial deck transformations act freely

Local injectivity makes the fixed point set open in the disk.
Its complement is open by continuity. A nontrivial transformation
therefore has no fixed point by connectedness of the disk. -/
namespace Bolza.Tube
open Set Filter Topology Metric

theorem deck_free {X : Type} {p : ℂ → X} {T : ℂ → ℂ}
    (hi : ∀ z ∈ ball (0:ℂ) 1, ∃ s ∈ 𝓝 z, InjOn p s)
    (hc : ContinuousOn T (ball (0:ℂ) 1))
    (deck : ∀ z ∈ ball (0:ℂ) 1, p (T z) = p z)
    (nontrivial : ∃ z ∈ ball (0:ℂ) 1, T z ≠ z) :
    ∀ z ∈ ball (0:ℂ) 1, z ≠ T z := by
  let D := ball (0:ℂ) 1
  let U := {z ∈ D | T z = z}
  let V := {z ∈ D | T z ≠ z}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,e⟩
    obtain ⟨s,hs,inj⟩ := hi z hz
    have hd : D ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have ht : s ∈ 𝓝 (T z) := e.symm ▸ hs
    filter_upwards [hd, hs, (hc.continuousAt hd).preimage_mem_nhds ht] with w hw hws hwt
    exact ⟨hw, inj hwt hws (deck w hw)⟩
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,e⟩
    have hd : D ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    exact inter_mem hd (((hc.continuousAt hd).ne_iff_eventually_ne continuousAt_id).mp e)
  have cover : D ⊆ U ∪ V := by
    intro z hz
    by_cases e : T z = z
    · exact Or.inl ⟨hz,e⟩
    · exact Or.inr ⟨hz,e⟩
  intro z hz e
  obtain ⟨w,hw,d⟩ := nontrivial
  obtain ⟨_,_,a,b⟩ := (convex_ball (0:ℂ) 1).isPreconnected U V hU hV cover
    ⟨z,hz,hz,e.symm⟩ ⟨w,hw,hw,d⟩
  exact b.2 a.2

#print axioms deck_free
end Bolza.Tube
