import RealQuadraticDisk
import WCoreAnalytic

/-! # The monic period coordinates in the spectral disk frames

The two atlases use the same geometric disks. The field w rotates a
vector in the centered frame to the unit frame of the monic curve.
A Beltrami coefficient therefore picks up the inverse square of w.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve Quasi Quasi.Weight Poincare.Center Metric
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {μ : Measure X} {ρ : Point → ℝ} {d : MonicDisks ρ}

structure MonicFrames (c : Tube.Centered p) (μ : Measure X) (d : MonicDisks ρ) where
  point : X → Point
  measure : MeasurePreserving point μ (SheetArea.measure ρ)
  cover : ∀ x z, z ∈ ball (0:ℂ) diskRadius → point (p x z) = d.cover (point x) z
  rotation : ∀ x z, z ∈ ball (0:ℂ) diskRadius →
    (d.φ (point (p x z)) 0 ^ 2)⁻¹ * d.φ (point x) z ^ 2 = square c x z

namespace MonicFrames
variable (k : MonicFrames c μ d) (a : ProductMetric ρ)

def w (x : X) := d.φ (k.point x) 0

theorem unit (x : X) : ‖k.w x‖ = 1 := d.unit _ _ (by simp)

def rotated (h : a.Q) (x : X) := (k.w x ^ 2)⁻¹ * a.quadratic.bel h (k.point x)

private theorem conjugate_phase (b v H : ℂ) (r : ℝ) (unit : ‖b‖ = 1)
    (e : b^2 * v = (r:ℂ)^2 * H) : star v = b^2 * (r^2 • star H) := by
  have n : ‖b^2‖ = 1 := by rw [norm_pow,unit,one_pow]
  have nz := norm_ne_zero_iff.mp (n.trans_ne one_ne_zero)
  have t := congrArg star e
  rw [star_mul',star_mul',show star ((r:ℂ)^2) = (r:ℂ)^2 by simp] at t
  rw [show star (b^2) = (b^2)⁻¹ from (Complex.inv_eq_conj n).symm] at t
  rw [Complex.real_smul,Complex.ofReal_pow,← t,mul_inv_cancel_left₀ nz]

theorem analytic (h : a.Q) : AnalyticSection p (square c) (k.rotated a h) := by
  intro x
  let H := d.combine (a.basis.symm h) (k.point x)
  have value (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      a.quadratic.bel h (d.cover (k.point x) z) =
        d.φ (k.point x) z ^ 2 * ((1-‖z‖^2)^2 • star (H z)) :=
    conjugate_phase _ _ _ _ (d.unit _ _ hz) (d.phase (a.basis.symm h) (k.point x) z hz)
  refine ⟨H,?_,?_,?_⟩
  · intro z hz
    exact (d.combine_hol _ _).analyticOnNhd isOpen_ball z (QCenter.small_ball hz)
  · have e := value 0 (by simp)
    rw [d.center,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_pow,one_smul] at e
    rw [rotated,e]
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mp
      ((k.unit x).trans_ne one_ne_zero))) _
  · intro z hz
    rw [rotated,k.cover x z hz,value z (QCenter.small_ball (ball_subset_closedBall hz)),
      ← mul_assoc,express,← k.rotation x z hz]
    rfl

#print axioms analytic
end MonicFrames
end
end Bolza.Geo
