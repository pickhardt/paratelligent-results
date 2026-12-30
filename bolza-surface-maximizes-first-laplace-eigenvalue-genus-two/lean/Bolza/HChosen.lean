import HBaseNorm
import SeventeenGlobal

/-! # Fixing the representative before choosing its hyperbolic metric

Only the curves are chosen here. In particular the center is the original
curve y² = x⁵ − x. The remaining uniformization data on these curves consist
of the probability measure, disk projections and their geometric laws.
-/
namespace Bolza.Geo
open MeasureTheory
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

def Quintic.Normal (q : Quintic) : Prop :=
  (∃ b c l e : ℂ, q.f = (Bolza.Quintic.mk b c l e 0 0 0).eval) ∧
    (∀ z, q.f z = 0 → ‖z‖ ≤ 1) ∧ ∃ z, ‖z‖ = 1 ∧ q.f z = 0

def chosen (x : Moduli) : Quintic := by
  classical
  exact if x = Quintic.base.moduli then Quintic.base else (normalized_quintic x).choose

theorem chosen_base : chosen Quintic.base.moduli = Quintic.base := by simp [chosen]

theorem chosen_spec (x : Moduli) : (chosen x).moduli = x ∧ (chosen x).Normal := by
  by_cases h : x = Quintic.base.moduli
  · rw [h,chosen_base]
    exact ⟨rfl,normalized_base⟩
  · rw [chosen,if_neg h]
    exact (normalized_quintic x).choose_spec

structure UniformDisk (q : Quintic) where
  ν : Measure q.Curve
  prob : IsProbabilityMeasure ν
  cover : q.Curve → ℂ → q.Curve
  centered : Tube.Centered cover
  charts : ∀ x, Disk.Chart ν (cover x)

abbrev ChosenDisks := (x : Moduli) → UniformDisk (chosen x)

def familyOn (D : ChosenDisks) : UniformFamily := fun x =>
  ⟨chosen x,(chosen_spec x).1,(D x).ν,(D x).prob,(D x).cover,(D x).centered,(D x).charts⟩

def chosenIdentification {q r : Quintic} (h : q = r) : q.Curve ≃ₜ r.Curve := by
  subst r
  exact Homeomorph.refl _

def centralId (D : ChosenDisks) :
    (familyOn D Quintic.base.moduli).Y.Curve ≃ₜ Quintic.base.Curve :=
  chosenIdentification chosen_base

#print axioms chosen_spec
#print axioms familyOn
end
end Bolza.Geo
