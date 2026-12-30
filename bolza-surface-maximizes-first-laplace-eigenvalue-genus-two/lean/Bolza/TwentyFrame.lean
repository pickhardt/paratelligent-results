import TwentyLocal
import TwentyPreserve
import TwentyLiftRel
import NineteenMultiplicity

/-! # A measure-preserving mirror frame from the lifted generators

The two reflections are their own inverses. The seventh power of
the rotation is its inverse. The chart law proves measurability
in both directions and invariance of ordinary area. -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X}

private def equivOf (centered : Tube.Centered p) (charts : ∀ y, Disk.Chart ν (p y))
    (g h : X → X) (a : LocalAction p g) (l : Function.LeftInverse h g)
    (r : Function.RightInverse h g) : X ≃ᵐ X where
  toFun := g
  invFun := h
  left_inv := l
  right_inv := r
  measurable_toFun := a.measurable centered charts
  measurable_invFun := (a.inverse l r).measurable centered charts

theorem Lifts.frame [CompactSpace X] {x : X} {F R C : X → X}
    (a : Lifts (p x) F R C) (centered : Tube.Centered p) (sys : PeriodDisk.BolzaSystole p)
    (charts : ∀ y, Disk.Chart ν (p y)) :
    ∃ f : Frame (Surface.area ν), Surface.Isometric p f ∧ Lifts (p x) (f.g 0) (f.g 1) (f.g 2) := by
  obtain ⟨hf,hr,hc⟩ := a.localAction centered
  have rel := a.relations (onto_center centered x)
  let flip := equivOf centered charts F F hf rel.ff rel.ff
  let rot := equivOf centered charts R (fun z => R (R (R (R (R (R (R z))))))) hr rel.rr rel.rr
  let cross := equivOf centered charts C C hc rel.cc rel.cc
  let m : Fin 3 → X ≃ᵐ X := ![flip,rot,cross]
  have H (i : Fin 3) : LocalAction p (m i) := by
    fin_cases i
    · exact hf
    · exact hr
    · exact hc
  let f : Frame (Surface.area ν) := ⟨m,fun i => preserve centered sys charts (m i) (H i)⟩
  exact ⟨f,fun i => (H i).scaled,a⟩

#print axioms Lifts.frame
end
end Bolza.Quasi.Mirrors
