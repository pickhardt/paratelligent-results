import ProjTurnGap
import ProjRawMeas

/-! # A common frame fixing the chosen reference disk

The exceptional angle at one designated center can be set to zero
without affecting measurability. This keeps the reference chart itself
unchanged. The same rotation works for all smooth fields and for all
measurable polynomial representatives differentiable off their seams.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {ν μ : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X}

theorem Resolution.preserve_at (r : Resolution μ p) (c : Tube.Centered p)
    (charts : ∀ x, Disk.Chart ν (p x)) (o : X) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧ turnCharts p a o = p o ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z) ∧
      Tube.Centered (turnCharts p a) ∧ (∀ x, Disk.Chart ν (turnCharts p a x)) ∧
      Tube.firstGap ν (turnCharts p a) = Tube.firstGap ν p ∧
      Tube.systole (turnCharts p a) = Tube.systole p ∧
      (∀ f : X → ℝ, Measurable f →
        (∀ᵐ x ∂μ, DifferentiableAt ℝ (chart p f x) 0) →
          AEStronglyMeasurable (fun x => a x * star (grad p f x)) μ) ∧
      ∃ s : Resolution μ (turnCharts p a), s.b = r.b ∧ s.lam = r.lam ∧ s.φ = r.φ := by
  classical
  obtain ⟨b,hb,m⟩ := c.borel_rotation (fun x => (charts x).meas)
  let a (x : X) := if x = o then (1 : ℂ) else b x
  have ha (x : X) : ‖a x‖ = 1 := by by_cases h : x = o <;> simp [a,h,hb]
  have ma : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have e : (fun x => turnCharts p a x z) =
        ({o} : Set X).piecewise (fun _ => p o z) (fun x => p x (b x * z)) := by
      funext x
      by_cases h : x = o <;> simp [turnCharts,a,h]
    rw [e]
    exact measurable_const.piecewise (measurableSet_singleton o) (m z hz)
  refine ⟨a,ha,?_,ma,center_turn ha c,chart_turn ha charts,turn_gap ha,
    turn_systole ha c charts,?_,r.turned ha,rfl,rfl,rfl⟩
  · funext z
    simp [turnCharts,a]
  · intro f hf hd
    have kn := chart_grad_ae hf ma (hd.mono fun x hx => turn_differentiable a x hx)
    apply kn.congr
    filter_upwards [hd] with x hx
    exact turn_gradient a x hx

#print axioms Resolution.preserve_at
end
end Bolza.Quasi.Surface
