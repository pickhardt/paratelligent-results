import NextGeometry
import NextInverse
import NextJet
import MirrorMathGeometry

/-! # A common parameter for the two active charts

In the centered mirror variable W, the two disk coordinates are
m(W) and m(-conj W). The second formula agrees on a neighborhood
with a genuine inverse chart by injectivity in the disk of squared
radius 0.41. This also supplies its metric jet. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

private theorem small_near {V : ℂ → ℂ} (cont : ContinuousAt V 0) (disk : ‖V 0‖ < 1)
    (small : ‖Mirror.mobius (V 0)‖^2 ≤ 0.23) :
    ∀ᶠ w in 𝓝 (0:ℂ), ‖Mirror.mobius (V w)‖^2 < 0.41 := by
  have h : ContinuousAt (fun w => Mirror.mobius (V w)) 0 :=
    (continuousAt_const.add cont).div
      (continuousAt_const.add (continuousAt_const.mul cont)) (Mirror.denom_ne disk)
  exact (h.norm.pow 2) (gt_mem_nhds (lt_of_le_of_lt small (by norm_num)))

omit [T2Space X] in
theorem both_charts (g : Word) {u : ℂ}
    (hu : ‖u‖^2 ≤ 0.17) (hc : ‖circle u‖^2 ≤ 0.23) :
    ∃ W Z : ℂ → ℂ, Nonempty (DiskMap W (mid u)) ∧ Nonempty (DiskMap Z (circle u)) ∧
      ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p (q.loc g u) w
        q.point (label g) x = place g (Mirror.mobius (W w)) ∧
        q.point (label (g ++ [2])) x = place (g ++ [2]) (Z w) ∧
        Z w = Mirror.mobius (-star (W w)) := by
  have small : ‖u‖ < 1 := by nlinarith
  have d (v : Word) := Frame.local_word (f:=q.mirrors) q.lift centered v
  obtain ⟨W,⟨f⟩,a⟩ := (d g).mid_germ_lift centered q.center u small
  obtain ⟨Z,⟨k⟩,b⟩ := (d (g ++ [2])).inverse_germ centered q.center (circle u)
    (by linarith only [hc])
  have e : ‖W 0‖ < 1 := by rw [f.center]; exact mid_inside small
  obtain ⟨_,turn⟩ := f.tangent (mid_inside small)
  have s := small_near turn.continuousAt e (by rw [f.center,mobius_mid small]; linarith only [hu])
  have t := small_near (V:=fun w => -star (W w)) turn.continuousAt.star.neg
    (by rwa [norm_neg,norm_star]) (by dsimp only; rw [f.center,mobius_cross small]; exact hc)
  refine ⟨W,Z,⟨f⟩,⟨k⟩,?_⟩
  filter_upwards [a,b,s,t] with w ha hb hs ht
  obtain ⟨v,hv,eq,le⟩ := ha
  change q.loc g v = Tube.scaled p (q.loc g u) w at le
  change q.loc (g ++ [2]) (Z w) = Tube.scaled p (q.loc (g ++ [2]) (circle u)) w ∧ _ at hb
  dsimp only at ht ⊢
  rw [q.loc_cross _ small] at hb
  rw [eq,mobius_mid hv] at hs
  rw [eq,mobius_cross hv] at ht
  rw [eq,mobius_mid hv,mobius_cross hv]
  refine ⟨?_,?_,q.loc_unique _ hb.2 ht (hb.1.trans (le.symm.trans (q.loc_cross g hv).symm))⟩
  · rw [← le]
    exact q.location g v hs.le
  · rw [← hb.1]
    exact q.location (g ++ [2]) (Z w) hb.2.le

#print axioms both_charts
end
end Bolza.Quasi.Surface.Layout
