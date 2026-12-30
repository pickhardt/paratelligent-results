import GSWeights
import GSLinear
import ClusterScalarOrigin
import Cluster

/-! # The scalar budget is determined by the raw crossing equations -/
namespace Klein.Moments
open Scalar Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

theorem allowance_pos : 0 < allowance := by
  norm_num [allowance,Weights.c0,Weights.coeffs,variance,channel]

def charge (lam T : ℕ → ℝ) (N : ℕ) :=
  high lam T N (poly Signs.varianceT variance.tm) / allowance

namespace Channels
variable {lam Q T H : ℕ → ℝ} (a : Channels lam Q T H)
include a

theorem mass : full lam Q (fun _ => 1) = 4 * H 0 / 3 - 1 := by
  have b := a.q 0 (by decide)
  simp only [F0,scalarValue,pow_zero] at b
  rw [full,b.tsum_eq]
  ring

theorem firstMoment : full lam Q (fun x => x-1) = 1-2 * H 1 / 3 := by
  have b := (a.q 1 (by decide)).neg
  simp only [F1,scalarValue,pow_one,sub_zero] at b
  have k : HasSum (fun i => (lam i-1)*Q i) (1-2 * H 1 / 3) := by
    convert b using 1
    · funext i;ring
    · ring
  exact k.tsum_eq

theorem thirdMoment : full lam Q (fun x => 1-Scalar.F3 x) =
    (4*H 0/3 - 1) + 2/7 - 2*H 3/3 := by
  have b := (a.q 0 (by decide)).sub (a.q 3 (by decide))
  simp only [F0,F3,scalarValue,pow_zero] at b
  have k : HasSum (fun i => (1-Scalar.F3 (lam i))*Q i)
      ((4*H 0/3 - 1) + 2/7 - 2*H 3/3) := by
    convert b using 1
    · funext i;unfold Scalar.F3;ring
    · ring
  exact k.tsum_eq

theorem trace_summable : Summable (fun i => poly Signs.varianceT variance.tm (lam i)*T i) := by
  rw [varianceT_eq]
  exact (weighted a.t variance.t 0 (by decide)).summable

def data (N : ℕ) (g : ∀ i, G ≤ lam i) (h : ∀ i, 2.698 ≤ lam (i+N))
    (qpos : ∀ i, 0 ≤ Q i) (tpos : ∀ i, 0 ≤ T i) :
    ScalarData (H 0) (H 1) (H 3) (charge lam T N) where
  H i := H (i+2)
  Q := full lam Q
  L := low lam T N
  U := high lam T N
  holomorphic i := a.nonneg _
  channel1 := a.nonneg _
  channel3 := rfl
  scalar _ e := tsum_nonneg fun i => mul_nonneg (e _ (g i)) (qpos i)
  low _ e := sum_nonneg fun i _ => mul_nonneg (e _ (g i)) (tpos i)
  high _ e := tsum_nonneg fun i => mul_nonneg (e _ (h i)) (tpos _)
  mass := a.mass
  firstMoment := a.firstMoment
  thirdMoment := a.thirdMoment
  varianceIdentity := a.identity N _ _ _ varianceQ_eq varianceT_eq (by decide) (by decide)
    varianceOrigin (by decide +kernel)
  firstIdentity := a.identity N _ _ _ firstQ_eq firstT_eq (by decide) (by decide)
    firstOrigin (by decide +kernel)
  fraction := div_mul_cancel₀ _ allowance_pos.ne'

#print axioms data
end Channels
end
end Klein.Moments
