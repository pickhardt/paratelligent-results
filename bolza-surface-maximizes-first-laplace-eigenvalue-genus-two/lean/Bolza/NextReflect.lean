import NextRows
import NextPair

/-! # Realization of an active mirror

The chart jet fixes the unit tangent frame in the shared mirror
coordinate. The second disk jet fixes the rotation of the radial
gradient. Both are obtained from the same pair of local inverse maps. -/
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
variable {d : ℕ} {t : Family} {e : Fin d → Fin 6 → Axes}

/-- The geometric identity is independent of the numerical bounds on
the transition. In particular, its second chart is specified by the
reflected disk coordinate alone. -/
def LocalMatch (t : Family) (b : Axes) (y : X) (j : Fin 6) (P : ℂ → ℝ) : Prop :=
  ∃ (a : Axes) (n : Neighbor) (Z : ℂ → ℂ) (d : DiskMap Z (Mirror.mobius (-star n.x.point)))
      (W : ℂ → ℂ),
    d.G = n.radial ((1-‖(Mirror.mobius (-star n.x.point))‖^2) • (Mirror.mobius (-star n.x.point))) ∧
    W 0 = n.x.point ∧
    HasFDerivAt W (((1-‖n.x.point‖^2)/2 : ℝ) • n.x.turn.toContinuousLinearMap) 0 ∧
    (fun w => a.raw t (Z w) - P w) =ᶠ[𝓝 (0:ℂ)] transition n.x t ∘ W ∧
    ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p y w
      ‖Z w‖^2 = ‖q.point j x‖^2 ∧ a.raw t (Z w) = b.raw t (q.point j x)

omit [T2Space X] in
theorem reflect_at (r : Rows t e) (i : Fin d) (g : Word) {u : ℂ}
    (hu : ‖u‖^2 ≤ 0.17) (hc : ‖circle u‖^2 ≤ 0.23)
    (V : ℂ → ℂ) (v : ∀ᶠ w in 𝓝 (0:ℂ),
      q.point (label g) (Tube.scaled p (q.loc g u) w) = V w) :
    q.LocalMatch t (e i (label (g ++ [2]))) (q.loc g u) (label (g ++ [2]))
      (fun w => (e i (label g)).raw t (V w)) := by
  have small : ‖u‖ < 1 := by nlinarith
  have mid_small := mid_inside small
  obtain ⟨W,Z,⟨f⟩,⟨k⟩,a⟩ := q.both_charts g hu hc
  obtain ⟨R,tr⟩ := f.tangent mid_small
  obtain ⟨h,b,err⟩ := r.error g i
  let x : Mirror.Transition ℝ := ⟨mid u,mid_small,
    by rw [mobius_mid small]; linarith only [hu],
    by rw [mobius_cross small]; exact hc,h,b,R⟩
  let z := Mirror.mobius (-star x.point)
  have near : z = circle u := mobius_cross small
  have dz : DiskMap Z z := near.symm ▸ k
  obtain ⟨D,gD⟩ := dz.radial_iso (by rw [near]; exact circle_inside small)
  let n : Neighbor := ⟨x,D⟩
  refine ⟨r.row (g ++ [2]) i,n,Z,dz,W,gD,f.center,tr,?_,?_⟩
  · filter_upwards [a,v] with w aw vw
    change (r.row (g ++ [2]) i).raw t (Z w) - (e i (label g)).raw t (V w) =
      Mirror.vector (Mirror.offset t) t.entries.length h (W w)
    rw [aw.2.2,← vw,aw.1,r.value,err]
  · filter_upwards [a] with w aw
    dsimp only
    rw [aw.2.1,place_norm,r.value]
    exact ⟨rfl,rfl⟩

#print axioms reflect_at
end
end Bolza.Quasi.Surface.Layout
