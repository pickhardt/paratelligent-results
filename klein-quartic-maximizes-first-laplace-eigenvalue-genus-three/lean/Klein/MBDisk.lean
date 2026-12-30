import HLDisk
import HLTest
/-! # Centered bounds from embedded geodesic disks

The area formula applies to arbitrary nonnegative continuous scalar
functions. The Beltrami coefficient on a disk is the complex conjugate
of a holomorphic quadratic differential divided by the density.
Transport to a tile frame changes its phase but not its modulus. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


open _root_.Metric Real

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {m : S → ℂ} {t : ℝ}
def volumeFactor (r : ℝ) := 4*r/(1-r^2)^2
def ringMean (p : ℂ → S) (h : S → ℝ) (r : ℝ) :=
  ∫ a in (0:ℝ)..2*π, h (p (circleMap 0 r a))

structure DiskAtlas (μ : Measure S) where
  pt : S → ℂ → S
  center : ∀ x, pt x 0 = x
  polar : ∀ x, ∀ h : S → ℝ, Continuous h → (∀ y, 0 ≤ h y) →
    IntervalIntegrable (fun r => volumeFactor r * ringMean (pt x) h r) volume 0 0.753 ∧
    (∫ r in (0:ℝ)..0.753, volumeFactor r * ringMean (pt x) h r) ≤ ∫ y, h y ∂μ

structure Differential (a : DiskAtlas μ) (m : S → ℂ) where
  q : S → ℂ → ℂ
  holomorphic : ∀ x, DifferentiableOn ℂ (q x) (ball 0 1)
  origin : ∀ x, q x 0 = conj (m x)
  pullback : ∀ x z, ‖z‖ < 1 → ‖m (a.pt x z)‖ = (1-‖z‖^2)^2 * ‖q x z‖

namespace Differential
variable {a : DiskAtlas μ} (d : Differential a m)

theorem cancel (x : S) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 0.753) :
    volumeFactor r * ringMean (a.pt x) (fun y => ‖m y‖^2) r =
      radial r * angular (d.q x) r := by
  have f (b : ℝ) : ‖m (a.pt x (circleMap 0 r b))‖^2 =
      ((1-r^2)^2)^2 * ‖d.q x (circleMap 0 r b)‖^2 := by
    rw [d.pullback _ _ (by rw [norm_circleMap_zero,abs_of_nonneg hr.1]; linarith only [hr.2]),
      norm_circleMap_zero,abs_of_nonneg hr.1,mul_pow]
  unfold ringMean angular radial volumeFactor
  simp_rw [f,intervalIntegral.integral_const_mul]
  have u : 0 < 1 - r^2 := by nlinarith only [hr.1,hr.2]
  field_simp
  ring

def centered (cm : Continuous m) (mass : (∫ y, ‖m y‖^2 ∂μ) = t^2) (x : S) :
    Centered (m x) t := by
  obtain ⟨p,h⟩ := a.polar x _ (cm.norm.pow 2) (fun _ => sq_nonneg _)
  have he : Set.EqOn (fun r => volumeFactor r * ringMean (a.pt x) (fun y => ‖m y‖^2) r)
      (fun r => radial r * angular (d.q x) r) (Set.uIcc 0 0.753) := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.753)]
    exact fun _ hr => d.cancel x hr
  have u : closedBall (0:ℂ) 0.753 ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  exact ⟨d.q x,⟨(d.holomorphic x).mono (ball_subset_ball (by norm_num)),
    (d.holomorphic x).continuousOn.mono (closure_ball_subset_closedBall.trans u)⟩,
    by rw [d.origin,RCLike.norm_conj],p.congr (ae_restrict_of_forall_mem measurableSet_uIoc (fun _ h => he (Set.uIoc_subset_uIcc h))),
    (intervalIntegral.integral_congr he).symm.trans_le (h.trans_eq mass)⟩

#print axioms centered
end Differential
end
end Klein.Stability.ComplexTest
