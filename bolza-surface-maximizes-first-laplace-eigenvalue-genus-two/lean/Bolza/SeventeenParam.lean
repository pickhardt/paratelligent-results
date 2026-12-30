import SeventeenQuotient
import SeventeenFrame

/-! # Local coordinates for a signed Fermi cylinder

The map g converts increments in the Fermi plane to centered
orthonormal coordinates on the surface. The axial scale K can vary
from point to point. -/
namespace Bolza.Tube
open Set Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

structure Parametrization (p : S × ℝ → X) (chart : X → ℂ → X) where
  proj : IsLocalHomeomorph p
  center : ∀ x, chart x 0 = x
  cont : ∀ x, ContinuousAt (chart x) 0
  a : ℝ → S
  axisLocal : IsLocalHomeomorph a
  r : S → ℝ
  section_eq : ∀ s, a (r s) = s
  g : S × ℝ → ℂ → ℂ
  zero : ∀ y, g y 0 = 0
  smooth : ∀ y, ContDiffAt ℝ 1 (g y) 0
  scale : ∀ y, ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ,
      ‖fderiv ℝ (g y) 0 z‖^2 = K^2 * z.re^2 + R^2 * z.im^2
  rep : ∀ y, ∀ᶠ z in 𝓝 (0:ℂ),
    p (a (r y.1 + z.re), y.2 + z.im) = chart (p y) (g y z)

namespace Parametrization
variable {p : S × ℝ → X} {chart : X → ℂ → X} (b : Parametrization p chart)

def normal (y : S × ℝ) : ℂ := (1/R) • fderiv ℝ (b.g y) 0 Complex.I

theorem normal_norm (y : S × ℝ) : ‖b.normal y‖ = 1 := by
  obtain ⟨_,_,e⟩ := b.scale y
  exact normal_unit e

def vert (t : ℝ) (x : ℝ) := (x-t) • Complex.I

theorem vert_deriv (t x : ℝ) : HasDerivAt (vert t) Complex.I x := by
  simpa only [one_smul] using ((hasDerivAt_id' x).sub_const t).smul_const Complex.I

theorem vert_zero (t : ℝ) : vert t t = 0 := by simp [vert]

end Parametrization
end
end Bolza.Tube
