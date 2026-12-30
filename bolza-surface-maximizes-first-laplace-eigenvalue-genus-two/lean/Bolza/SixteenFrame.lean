import SixteenRadial

/-! # Unit-frame data on a family of centered Poincaré charts

At a point of a chart the two coefficient functions have a common
frame phase. At the center the same phase enters the first jets
squared. The common connection term cancels in the Wronskian.
-/
namespace Bolza.Disk
open Metric MeasureTheory Bolza.Crossing
noncomputable section
set_option maxHeartbeats 1800000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X}

structure Frames (P : JetPair ν) (p : X → ℂ → X) where
  chart : ∀ x, Chart ν (p x)
  center : ∀ x, p x 0 = x
  f : X → ℂ → ℂ
  g : X → ℂ → ℂ
  hf : ∀ x, DifferentiableOn ℂ (f x) (ball 0 1)
  hg : ∀ x, DifferentiableOn ℂ (g x) (ball 0 1)
  phase : X → ℂ → ℂ
  unit : ∀ x z, z ∈ ball (0:ℂ) 1 → ‖phase x z‖ = 1
  metric : ∀ x z, z ∈ ball (0:ℂ) 1 →
    P.u 0 0 (p x z) = phase x z * ((1-‖z‖^2 : ℝ) : ℂ) * f x z ∧
    P.u 1 0 (p x z) = phase x z * ((1-‖z‖^2 : ℝ) : ℂ) * g x z
  jets : ∀ x, ∃ c : ℂ,
    P.u 0 1 x = phase x 0 ^ 2 * (deriv (f x) 0 / 2 + c * f x 0) ∧
    P.u 1 1 x = phase x 0 ^ 2 * (deriv (g x) 0 / 2 + c * g x 0)

namespace Frames
variable {P : JetPair ν} {p : X → ℂ → X} (a : Frames P p)

omit [T2Space X] [BorelSpace X] in
theorem hu (x : X) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    P.U (p x z) = (1-‖z‖^2)^2 * energy (a.f x) (a.g x) z := by
  obtain ⟨u,v⟩ := a.metric x z hz
  simp only [JetPair.U, energy, u, v, norm_mul, a.unit x z hz, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]

omit [T2Space X] [BorelSpace X] in
theorem hc (x : X) : AtCenter P x (a.f x) (a.g x) := by
  have h : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c,j⟩ := a.jets x
  have m := a.metric x 0 h
  simp only [a.center, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Complex.ofReal_one, mul_one] at m
  exact ⟨a.phase x 0, c, a.unit x 0 h, m.1, m.2, j⟩

def radial (x : X) (hi : Set.InjOn (p x) (patch 0.3547)) : RadialData P x :=
  radialData (a.chart x) hi (a.hf x) (a.hg x) (a.hu x) (a.hc x)

#print axioms hu
#print axioms hc
#print axioms radial
end Frames
end
end Bolza.Disk
