import IChartAngles
import IChartConstruct
import HChosen
import ProjTurnGap

/-! # Measurable framing of the selected models

A centered atlas can have completely arbitrary angular choices. Rotate
each noncentral model once, simultaneously for every coordinate. The
marked central atlas stays fixed. Both the test quotient and systole are
unchanged, and all forward algebraic expressions survive the rotation.
-/
namespace Bolza.Geo
open Crossing Filter Topology MeasureTheory Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

namespace UniformDisk
variable {Y : Quintic} (d : UniformDisk Y)

private theorem frame :
    ∃ a : Y.Curve → ℂ, (∀ x, ‖a x‖ = 1) ∧
      ∀ z ∈ Tube.unitDisk, Measurable (fun x => d.cover x (a x * z)) :=
  d.centered.borel_rotation (fun x => (d.charts x).meas)

def framed : UniformDisk Y where
  ν := d.ν
  prob := d.prob
  cover := turnCharts d.cover d.frame.choose
  centered := center_turn d.frame.choose_spec.1 d.centered
  charts := chart_turn d.frame.choose_spec.1 d.charts

theorem framed_rotation :
    ∃ a : Y.Curve → ℂ, (∀ x, ‖a x‖ = 1) ∧ d.framed.cover = turnCharts d.cover a :=
  ⟨d.frame.choose,d.frame.choose_spec.1,rfl⟩

theorem framed_meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => d.framed.cover x z) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
  exact d.frame.choose_spec.2 z hz

theorem framed_gap :
    Tube.firstGap d.framed.ν d.framed.cover = Tube.firstGap d.ν d.cover :=
  turn_gap d.frame.choose_spec.1

theorem framed_systole : Tube.systole d.framed.cover = Tube.systole d.cover := by
  letI := d.prob
  exact turn_systole d.frame.choose_spec.1 d.centered d.charts

theorem framed_forward (h : Forward Y d.cover) : Forward Y d.framed.cover :=
  h.turn d.frame.choose

end UniformDisk

/-- Keep the marked Bolza atlas unchanged. -/
def borelDisks (D : ChosenDisks) : ChosenDisks := by
  classical
  exact fun x => if x = Quintic.base.moduli then D x else (D x).framed

variable (D : ChosenDisks)

theorem borelBase : borelDisks D Quintic.base.moduli = D Quintic.base.moduli := by
  simp [borelDisks]

theorem borelGap (x : Moduli) :
    gapOf (familyOn (borelDisks D)) x = gapOf (familyOn D) x := by
  change Tube.firstGap ((borelDisks D) x).ν ((borelDisks D) x).cover =
    Tube.firstGap (D x).ν (D x).cover
  unfold borelDisks
  split
  · rfl
  · exact (D x).framed_gap

theorem borelSystole (x : Moduli) :
    (familyOn (borelDisks D) x).sys = (familyOn D x).sys := by
  change Tube.systole ((borelDisks D) x).cover = Tube.systole (D x).cover
  unfold borelDisks
  split
  · rfl
  · exact (D x).framed_systole

theorem borelForward (x : Moduli) (h : AlgebraicDisks (familyOn D x)) :
    AlgebraicDisks (familyOn (borelDisks D) x) := by
  change Forward (chosen x) ((borelDisks D) x).cover
  unfold borelDisks
  split
  · exact h
  · exact (D x).framed_forward h

variable (meas : ∀ᶠ z in 𝓝 (0:ℂ),
    Measurable (fun x => (familyOn (borelDisks D) Quintic.base.moduli).cover x z))

include meas in
theorem borelMeas (x : Moduli) :
    ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun y => (familyOn (borelDisks D) x).cover y z) := by
  by_cases e : x = Quintic.base.moduli
  · subst x
    exact meas
  · change ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun y => ((borelDisks D) x).cover y z)
    rw [borelDisks,if_neg e]
    exact (D x).framed_meas

/-- Only the fixed central frame needs its own measurability law. -/
def borelCharts
    (l : ∀ x, 3.838886 ≤ gapOf (familyOn D) x → AlgebraicDisks (familyOn D x))
    (x : Moduli) (h : 3.838886 ≤ gapOf (familyOn (borelDisks D)) x) :
    CurveCharts (familyOn (borelDisks D) x) :=
  (borelForward D x (l x (by rwa [← borelGap D x]))).charts (borelMeas D meas x)

#print axioms borelGap
#print axioms borelSystole
#print axioms borelCharts
end
end Bolza.Geo
