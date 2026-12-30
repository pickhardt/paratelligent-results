import NextTransport

/-! # A common disk family for the spectral and period calculations

A bijection labels the same points in the two models. Its area law
and the differential chart information are explicit. The center,
area of a chart, total area and systole of the period model follow.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Set DiskCharts
open Crossing Crossing.OctagonCentral
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

structure CommonMetric (B : Uniformized Quintic.base.moduli) (ρ : Point → ℝ) where
  positive : ∀ p, 0 < ρ p
  e : Point ≃ B.Y.Curve
  measure : ∀ s : Set Point, SheetArea.measure ρ s = Quasi.Surface.area B.ν (e '' s)
  velocity : Point → ℂ → ℂ
  charts : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Front (pulled B e x) (velocity x) z ∨ Back (pulled B e x) (velocity x) z
  isometry : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Real.sqrt (ρ (pulled B e x z)) * ‖velocity x z‖ = 2 / (1 - ‖z‖^2)
  rotations : ∀ g : Point ≃ Point, Biholomorphic g → ∀ x,
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, g (pulled B e x z) = pulled B e (g x) (a * z)

namespace CommonMetric
variable {B : Uniformized Quintic.base.moduli} {ρ : Point → ℝ}
    (m : CommonMetric B ρ) (q : OctagonCentral B)

include m in
theorem total : (SheetArea.measure ρ).real univ = 4 * Real.pi := by
  letI := B.prob
  rw [Measure.real,m.measure,image_univ,m.e.surjective.range_eq]
  exact Quasi.Surface.area_volume B.ν

def data : HyperbolicData ρ where
  positive := m.positive
  total := m.total
  cover := pulled B m.e
  center := pulled_center m.e
  velocity := m.velocity
  charts := m.charts
  isometry := m.isometry
  area x s hs hb hi := (m.measure _).trans (pulled_area m.e x s hs hb hi)
  rotations := m.rotations
  systole := pulled_lengths m.e q

theorem same_chart (x : Point) (z : ℂ) :
    m.e ((m.data q).cover x z) = B.cover (m.e x) z :=
  m.e.apply_symm_apply _

#print axioms total
#print axioms data
#print axioms same_chart
end CommonMetric
end
end Bolza.Geo
