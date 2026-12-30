import HJets
import SixteenFrame

/-! The frame and the first jet are computed from the same coefficient. -/
namespace Bolza.Crossing
open MeasureTheory Metric Topology Filter Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X → ℂ → X} {c : Tube.Centered p}
    {ν : Measure X} [IsFiniteMeasure ν]

def unitFrames (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (a : Fin 2 → OneForm c) (d : ∀ x, Disk.Chart ν (p x)) :
    Disk.Frames (unitPair ν m a) p where
  chart := d
  center := c.center
  f := diskForm c (a 0).value
  g := diskForm c (a 1).value
  hf x := ((a 0).hol x).differentiableOn
  hg x := ((a 1).hol x).differentiableOn
  phase x z := star (phase c x z)
  unit x z hz := (norm_star _).trans (unit c x hz)
  metric x z hz := by
    change (a 0).jet 0 _ = _ ∧ (a 1).jet 0 _ = _
    rw [OneForm.jet_zero,OneForm.jet_zero]
    exact ⟨diskForm_law c _ _ hz,diskForm_law c _ _ hz⟩
  jets x := by
    have u : phase c x 0 = 1 := by
      have v := transition_at_origin c x
      rw [transition,deriv_shift (mem_ball_self one_pos),show gap 0 = 1 by simp [gap],
        div_one] at v
      exact v
    refine ⟨0,?_⟩
    simp only [unitPair,OneForm.jet,repeated,pow_one,u,star_one,one_pow,zero_mul,add_zero,one_mul]
    trivial

end
end Bolza.Crossing
