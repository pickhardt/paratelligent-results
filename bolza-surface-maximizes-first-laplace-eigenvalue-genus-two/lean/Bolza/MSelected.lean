import MRotate
import MScalar
import IGreenCanonical
import IChartBorel
import IChartCriterion

/-! # A central spectral basis with no angular measurability hypothesis

Reorient the central surface while fixing the marked chart. The same
real eigenbasis and heat trace work in the new charts. All gaps and
all noncentral disks stay unchanged.
-/
namespace Bolza.Geo
open Quasi Quasi.Surface Filter Topology MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 44000

structure CentralBasis (D : ChosenDisks) where
  mark : (sharedBase D).Y.Curve
  sides : Mirrors.Oct.Presentation ((sharedBase D).cover mark)
  basis : DiskBasis (area (sharedBase D).ν) (sharedBase D).cover
  trace : Thermal.DiskTrace (sharedBase D).ν (sharedBase D).cover basis.lam

namespace CentralBasis
variable {D : ChosenDisks} (s : CentralBasis D)

private theorem available :
    ∃ a : (sharedBase D).Y.Curve → ℂ, (∀ x, ‖a x‖ = 1) ∧
      turnCharts (sharedBase D).cover a s.mark = (sharedBase D).cover s.mark ∧
      ∀ z ∈ Tube.unitDisk, Measurable fun x => turnCharts (sharedBase D).cover a x z :=
  orient_at (sharedBase D).centered (sharedBase D).charts s.mark

private def angle : (sharedBase D).Y.Curve → ℂ := s.available.choose

private theorem unit (x : (sharedBase D).Y.Curve) : ‖s.angle x‖ = 1 :=
  s.available.choose_spec.1 x

private def disk : UniformDisk (chosen Quintic.base.moduli) where
  ν := (sharedBase D).ν
  prob := (sharedBase D).prob
  cover := turnCharts (sharedBase D).cover s.angle
  centered := center_turn s.unit (sharedBase D).centered
  charts := chart_turn s.unit (sharedBase D).charts

private def model (u : UniformDisk (chosen Quintic.base.moduli)) :
    Crossing.Uniformized Quintic.base.moduli :=
  ⟨chosen Quintic.base.moduli,(chosen_spec _).1,u.ν,u.prob,u.cover,u.centered,u.charts⟩

private def at_mark : CentralSpectral (model s.disk) := by
  have side : Mirrors.Oct.Presentation (turnCharts (sharedBase D).cover s.angle s.mark) := by
    have e : turnCharts (sharedBase D).cover s.angle s.mark = (sharedBase D).cover s.mark :=
      s.available.choose_spec.2.1
    rw [e]
    exact s.sides
  exact {
    mark := s.mark
    sides := side
    res := (s.basis.orient s.unit).spectralData
    trace := Layout.rotate_trace s.unit s.trace
    meas := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
      exact s.available.choose_spec.2.2 z hz
  }

def family : ChosenDisks := by
  classical
  exact fun x => if e : x = Quintic.base.moduli then e.symm ▸ s.disk else D x

private theorem at_base : s.family Quintic.base.moduli = s.disk := by
  simp [family]

/-- At the marked surface the two normalizations together give a single rotation. -/
theorem base_rotation :
    ∃ a : (chosen Quintic.base.moduli).Curve → ℂ, (∀ x, ‖a x‖ = 1) ∧
      (borelDisks s.family Quintic.base.moduli).cover =
        turnCharts (D Quintic.base.moduli).cover a := by
  rw [borelBase,s.at_base]
  exact ⟨s.angle,s.unit,rfl⟩

private theorem elsewhere {x : Moduli} (ne : x ≠ Quintic.base.moduli) :
    s.family x = D x := by
  simp [family,ne]

private theorem identify : model s.disk = sharedBase (borelDisks s.family) :=
  congrArg model ((borelBase s.family).trans s.at_base).symm

def spectral : CentralSpectral (sharedBase (borelDisks s.family)) :=
  Eq.mp (congrArg CentralSpectral s.identify) s.at_mark

theorem same_spectrum : s.spectral.res.lam = s.basis.lam := by
  have h {B C : Crossing.Uniformized Quintic.base.moduli} (e : B = C)
      (v : CentralSpectral B) : (Eq.mp (congrArg CentralSpectral e) v).res.lam = v.res.lam := by
    cases e
    rfl
  exact h s.identify s.at_mark

theorem gap (x : Moduli) : gapOf (familyOn s.family) x = gapOf (familyOn D) x := by
  change Tube.firstGap (s.family x).ν (s.family x).cover = Tube.firstGap (D x).ν (D x).cover
  by_cases ne : x = Quintic.base.moduli
  · subst x
    rw [s.at_base]
    exact turn_gap (p:=(sharedBase D).cover) (ν:=(sharedBase D).ν) s.unit
  · rw [s.elsewhere ne]

theorem ordinary (o : OrdinaryDisks D) : OrdinaryDisks s.family := by
  intro x high
  rw [s.gap] at high
  by_cases e : x = Quintic.base.moduli
  · subst x
    rw [s.at_base]
    intro y hy hn
    have j := o Quintic.base.moduli high y hy hn
    let r : ℂ → ℂ := fun z => s.angle y * z
    have hr : DifferentiableAt ℂ r 0 := (differentiableAt_const _).mul differentiableAt_id
    have t : DifferentiableAt ℂ (fun z => (chosen Quintic.base.moduli).xCoord
        ((D Quintic.base.moduli).cover y z)) (r 0) := by
      rw [show r 0 = 0 from mul_zero _]
      exact j
    exact t.comp (0:ℂ) hr
  · rw [s.elsewhere e]
    exact o x high

theorem scalar (b : ScalarSpectra D) : ScalarSpectra (borelDisks s.family) := by
  intro x ne high
  rw [borelGap,s.gap] at high
  obtain ⟨r⟩ := b x ne high
  change Nonempty (DiskBasis (area ((borelDisks s.family) x).ν) ((borelDisks s.family) x).cover)
  rw [borelDisks,if_neg ne,s.elsewhere ne]
  obtain ⟨a,u,e⟩ := (D x).framed_rotation
  rw [e]
  exact ⟨r.orient u⟩

theorem upper :
    Module.rank ℝ ((Poincare.Center.canonical (sharedBase (borelDisks s.family)).centered
      (area (sharedBase (borelDisks s.family)).ν)).core
        (central_stokes _)).diskTests.toLowering.harmonic ≤ 6 :=
  s.spectral.upper

#print axioms base_rotation
#print axioms spectral
#print axioms same_spectrum
#print axioms gap
#print axioms ordinary
#print axioms scalar
#print axioms upper
end CentralBasis
end
end Bolza.Geo
