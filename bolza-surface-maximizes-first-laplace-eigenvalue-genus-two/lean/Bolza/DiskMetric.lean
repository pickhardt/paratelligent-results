import DiskFront
import DiskBack

/-! Input from uniformization, Gauss–Bonnet and the Bolza systole.
Only local coordinates, lengths, and areas occur in the metric data.
The cover is specified on the open disk. Its values outside the disk
will be replaced before passing to the measurable model. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Set Filter Topology DiskCharts
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

structure HyperbolicData (ρ : Point → ℝ) where
  positive : ∀ p, 0 < ρ p
  total : (SheetArea.measure ρ).real univ = 4 * Real.pi
  cover : Point → ℂ → Point
  center : ∀ x, cover x 0 = x
  velocity : Point → ℂ → ℂ
  charts : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Front (cover x) (velocity x) z ∨ Back (cover x) (velocity x) z
  isometry : ∀ x z, z ∈ ball (0:ℂ) 1 →
    Real.sqrt (ρ (cover x z)) * ‖velocity x z‖ = 2 / (1 - ‖z‖^2)
  area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (cover x) s →
    SheetArea.measure ρ (cover x '' s) = ∫⁻ z in s, PeriodDisk.areaDensity z
  rotations : ∀ g : Point ≃ Point, Biholomorphic g → ∀ x,
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, g (cover x z) = cover (g x) (a * z)
  systole : PeriodDisk.BolzaSystole cover

namespace HyperbolicData
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

def phase (x : Point) (z : ℂ) : ℂ :=
  ((1 - ‖z‖^2 : ℝ) : ℂ) * (Real.sqrt (ρ (m.cover x z)) : ℂ) * m.velocity x z / 2

def form (i : Fin 2) (x : Point) (z : ℂ) : ℂ :=
  coeff ρ (m.cover x) (m.velocity x) i z / 2

theorem analytic (i : Fin 2) (x : Point) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ (m.form i x) z := by
  have a : AnalyticAt ℂ (coeff ρ (m.cover x) (m.velocity x) i) z := by
    rcases m.charts x z hz with h|h
    · exact h.analytic m.positive i
    · exact h.analytic m.positive i
  exact a.fun_div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)

theorem unit (x : Point) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖m.phase x z‖ = 1 := by
  have e := m.isometry x z hz
  rw [mem_ball,dist_zero_right] at hz
  have hp := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide : 2 ≠ 0))
  rw [phase,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc,e,
    mul_div_cancel₀ _ hp.ne']
  norm_num

theorem regular (x : Point) : m.velocity x 0 ≠ 0 := by
  intro h
  have e := m.unit x (z := 0) (by simp)
  simp [phase,h] at e

theorem frame (i : Fin 2) (x : Point) (z : ℂ) :
    m.phase x z * rawOmega ρ i (m.cover x z) =
      ((1 - ‖z‖^2 : ℝ) : ℂ) * m.form i x z := by
  unfold phase form coeff
  ring

theorem norm_formula (i : Fin 2) (x : Point) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖rawOmega ρ i (m.cover x z)‖ = ‖((1 - ‖z‖^2 : ℝ) : ℂ) * m.form i x z‖ := by
  have e := congrArg norm (m.frame i x z)
  rw [norm_mul,m.unit x hz,one_mul] at e
  exact e

#print axioms analytic
#print axioms unit
#print axioms regular
#print axioms frame
#print axioms norm_formula
end HyperbolicData
end
end Bolza.Geo
