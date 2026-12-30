import NineteenTilesBase
import SeventeenShortest

/-! # A shortest lift of a finite orbit

One surjective centered disk makes every centered disk surjective.
A single lift then bounds the search for a shortest one by a compact
subdisk, where the preimage of a finite orbit is closed. -/
namespace Bolza.Quasi.Mirrors
open Metric MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

theorem onto_center (centered : Tube.Centered p) (x y : X) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ p x z = y := by
  obtain ⟨o,onto⟩ := centered.onto
  obtain ⟨b,hb,eb⟩ := onto x
  obtain ⟨w,hw,ew⟩ := onto y
  obtain ⟨r,hr,move⟩ := centered.move o b hb
  rw [eb] at move
  refine ⟨Tube.shift b r w,?_,(move w hw).trans ew⟩
  simpa only [mem_ball,dist_zero_right] using Tube.shift_ball hb hr hw

variable [T2Space X] [MeasurableSpace X] {ν : Measure X}

theorem least (centered : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x)) (x : X)
    {s : Set X} (fin : s.Finite) (ne : s.Nonempty) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ p x z ∈ s ∧ ∀ w : ℂ, ‖w‖ < 1 → p x w ∈ s → ‖z‖ ≤ ‖w‖ := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨u,hu,eu⟩ := onto_center centered x y
  let K := closedBall (0:ℂ) ‖u‖
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have c : Continuous (K.restrict (p x)) :=
    continuousOn_iff_continuous_restrict.mp ((charts x).cont.mono (closedBall_subset_ball hu))
  have compact := (fin.isClosed.preimage c).isCompact
  have h : (K.restrict (p x) ⁻¹' s).Nonempty := by
    have inK : u ∈ K := by simp [K,mem_closedBall]
    exact ⟨⟨u,inK⟩,show p x u ∈ s by rwa [eu]⟩
  obtain ⟨z,hz,m⟩ := compact.exists_isMinOn h
    (f:=fun z => ‖(z:ℂ)‖) continuous_subtype_val.norm.continuousOn
  have small : ‖(z:ℂ)‖ ≤ ‖u‖ := by simpa only [K,mem_closedBall,dist_zero_right] using z.property
  refine ⟨z,small.trans_lt hu,hz,?_⟩
  intro w _ hw
  rcases le_total ‖u‖ ‖w‖ with h'|h'
  · exact small.trans h'
  · have inK : w ∈ K := by simpa only [K,mem_closedBall,dist_zero_right]
    exact @m ⟨w,inK⟩ hw

#print axioms onto_center
#print axioms least
end
end Bolza.Quasi.Mirrors
