import ClusterScalar
import Cluster
import QuadCompose
/-! Two inequalities for the same spectral weight. The shift by G is
built into the integer coefficient list for the variance functional. -/
namespace Klein.Scalar
open Quad
open Signs (varianceT)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000

def W (x : ℝ) := poly varianceT variance.tm x / allowance
def P (x : ℝ) := x-1 + 3/4 * F3 x
def cubicP : Poly := compose [2677932906600000,S] [-264,180,70,-7]
def cden : ℤ := S^4 * 336
def wden : ℤ := -(4*variance.constant) - 3*variance.c0
def wnum := sc (4*variance.tm) varianceT
def cost : Poly := plus (sc cden wnum) (sc (-1240*wden) (0::cubicP))
def tail : Poly := plus (sc (9*cden) wnum) (sc (-200*wden) cubicP)

private theorem cubicEq (x : ℝ) : ev cubicP (x-G) = cden * P x := by
  rw [cubicP,evalCompose]
  norm_num [ev,G,cden,S,P,F3]
  ring

private theorem weightEq (x : ℝ) (h : 0 < allowance) :
    ev wnum (x-G) = wden * W x := by
  have e : (wden:ℝ) = 4*allowance := by
    rw [wden,allowance]; push_cast; ring
  rw [wnum,evalSc,e,W,poly,hom]
  change _ = 4*allowance * (↑variance.tm * ev varianceT (x-G) / allowance)
  push_cast
  field_simp; ring

theorem low (x : ℝ) (h : 0 < allowance) (hx : G ≤ x) (hu : x ≤ 2.698) :
    1240 * (x-G) * P x ≤ W x := by
  rcases hx.eq_or_lt with rfl|lt
  · rw [sub_self,mul_zero,zero_mul]
    apply div_nonneg _ h.le
    exact mul_nonneg (by exact_mod_cast (show 0 ≤ variance.tm by decide))
      (Signs.varianceT_sign _ _ (by norm_num [G,cutoff]) zero_le_one)
  let t := (x-G)/0.00501677335
  have tl : 0 < t := div_pos (sub_pos.mpr lt) (by norm_num)
  have tu : t ≤ 4 := by unfold t G; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have ok : Signs.check 0 (argument (compose [0,5016773350000] cost)) = true := by
    decide +kernel
  have a := composeInterval ok tl tu
  rw [show ev [0,5016773350000] t / S = x-G by norm_num [t,ev,S]; ring,
    cost,evalPlus,evalSc,weightEq x h,evalSc,ev,cubicEq] at a
  push_cast at a
  have d : (0:ℝ) < (cden:ℝ)*wden := by
    exact_mod_cast (show 0 < cden*wden by decide +kernel)
  apply le_of_mul_le_mul_left _ d
  linarith only [a]

theorem high (x : ℝ) (h : 0 < allowance) (hx : 2.698 ≤ x) :
    P x ≤ 0.045*W x := by
  have ok : Signs.check 21 (compose [20067093400000,S] tail) = true := by
    decide +kernel
  have a := composeSign ok (sub_nonneg.mpr hx)
  rw [show ev [20067093400000,S] (x-2.698) / S = x-G by norm_num [G,ev,S]; ring,
    tail,evalPlus,evalSc,weightEq x h,evalSc,cubicEq] at a
  push_cast at a
  have d : (0:ℝ) < (cden:ℝ)*wden := by
    exact_mod_cast (show 0 < cden*wden by decide +kernel)
  apply le_of_mul_le_mul_left _ d
  linarith only [a]

#print axioms low
#print axioms high
end
end Klein.Scalar
