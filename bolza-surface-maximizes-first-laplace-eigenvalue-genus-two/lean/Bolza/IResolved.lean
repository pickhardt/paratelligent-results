import IFrameSpectrum
import IChosenData

/-! # A common spectrum at the center -/
namespace Bolza.Geo
open MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 720000
set_option maxRecDepth 32000

structure AnalyticalLaws (D : ChosenDisks) where
  frames : ∀ x, 3.838886 ≤ gapOf (familyOn D) x → Crossing.FrameLaws (familyOn D x)
  basis : ∀ x, x ≠ Quintic.base.moduli → 3.838886 ≤ gapOf (familyOn D) x →
    Crossing.Eigenbasis (familyOn D x)

def AnalyticalLaws.resolve {D : ChosenDisks} (b : AnalyticalLaws D)
    (s : CentralSpectral (sharedBase D)) : SpectralLaws D := by
  intro x h
  apply (b.frames x h).spectrum
  by_cases e : x = Quintic.base.moduli
  · subst x
    exact Crossing.Eigenbasis.ofTrace s.res s.trace
  · exact b.basis x e h

#print axioms AnalyticalLaws.resolve
end
end Bolza.Geo
