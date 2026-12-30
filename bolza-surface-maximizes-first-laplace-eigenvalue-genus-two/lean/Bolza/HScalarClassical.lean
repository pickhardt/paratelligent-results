import HScalarAngle
import HScalarFrame
import HScalarMean
import HScalarSobolev

/-! # The two classical estimates are independent of the chosen frame

Both estimates can be used on the original marked surface. The change
of frame needed to choose measurable coefficients preserves the circle
average as well as both terms in the elliptic graph norm.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {X : Type} {p : X → ℂ → X} {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1)

def SphericalMean.turned {l : ℝ} (s : SphericalMean p l) :
    SphericalMean (turnCharts p a) l where
  B := s.B
  V := s.V
  initial := s.initial
  zero := s.zero
  db := s.db
  dv := s.dv
  cv := s.cv
  mean := by
    intro f c e x r hr
    obtain ⟨h,u⟩ := unturn_c2 ha c
    have k (x : X) : lap p f x = l * f x := by rw [u,e x]
    exact (Disk.average_rotate (f ∘ p x) (circleSq r) (ha x)).trans (s.mean f h k x r hr)

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

include ha in
theorem sobolev_turned (s : Green.SobolevEstimate μ p) :
    Green.SobolevEstimate μ (turnCharts p a) := by
  obtain ⟨K,hK,h⟩ := s
  refine ⟨K,hK,?_⟩
  intro u v cu e
  obtain ⟨b,k⟩ := unturn_c2 ha cu
  exact h u v b (fun x => by rw [k,e x])

variable [T2Space X] {ν : Measure X} [IsProbabilityMeasure ν]
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

/-- Both classical inputs can be given before fixing a measurable frame. -/
theorem Layout.measurable_surface (trace : Thermal.DiskTrace ν p q.res.lam)
    (mean : SphericalMean p (q.res.lam 0)) (sob : Green.SobolevEstimate (area ν) p) :
    ∃ (b : X → ℂ) (c : Tube.Centered (turnCharts p b))
      (d : ∀ x, Disk.Chart ν (turnCharts p b x)) (s : Layout ν (turnCharts p b) c d),
      (∀ x, ‖b x‖ = 1) ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => turnCharts p b x z) ∧
      s.center = q.center ∧ turnCharts p b s.center = p q.center ∧
      s.res.lam = q.res.lam ∧ Tube.firstGap ν (turnCharts p b) = Tube.firstGap ν p ∧
      Tube.systole (turnCharts p b) = Tube.systole p ∧
      Thermal.DiskTrace ν (turnCharts p b) s.res.lam ∧
      Nonempty (SphericalMean (turnCharts p b) (s.res.lam 0)) ∧
      Green.SobolevEstimate (area ν) (turnCharts p b) := by
  obtain ⟨b,c,d,s,hb,m,o,k,l,g,t,r⟩ := q.measurable_layout trace
  refine ⟨b,c,d,s,hb,m,o,k,l,g,t,r,?_,sobolev_turned hb sob⟩
  rw [l]
  exact ⟨mean.turned hb⟩

/-- Alternatively, neither analytic input needs to refer to the surface.
The constants do not depend on the chosen realization. -/
theorem Realization.classical_of_disk (u : Realization ν p charts) (c : Tube.Centered p)
    (pol : DiskPolarEquation) (sob : DiskSobolev) :
    Nonempty (SphericalMean p (u.res.lam 0)) ∧ Green.SobolevEstimate (area ν) p := by
  have positive : 0 < u.res.lam 0 := by
    rw [u.first]
    linarith only [(u.enclosure c).1]
  exact ⟨u.res.spherical_of_disk c positive pol,sobolev_of_disk c charts u.lengths sob⟩

#print axioms Realization.classical_of_disk
#print axioms Layout.measurable_surface
#print axioms SphericalMean.turned
#print axioms sobolev_turned
end
end Bolza.Quasi.Surface
