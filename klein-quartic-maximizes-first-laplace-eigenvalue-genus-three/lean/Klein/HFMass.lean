import GDTrial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The common collar weight

The density for the norm of a holomorphic quadratic differential in
the flat collar coordinate, expressed in signed normal distance r, is
sech³ r. The exact primitive makes the endpoint calculation short.
-/
namespace Klein.Core
open Finset MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
def modeWeight (r : ℝ) := 1 / (cosh r)^3
def modeMass := ∫ r in (-1.48:ℝ)..1.48, modeWeight r
def modePrimitive (r : ℝ) := (arctan (sinh r) + sinh r / (cosh r)^2)/2

theorem modeContinuous : Continuous modeWeight := by
  unfold modeWeight
  exact continuous_const.div (continuous_cosh.pow 3) fun _ => by positivity

theorem modeDeriv (r : ℝ) : HasDerivAt modePrimitive (modeWeight r) r := by
  have d := (((hasDerivAt_sinh r).arctan).add
    ((hasDerivAt_sinh r).div ((hasDerivAt_cosh r).pow 2) (by positivity))).div_const 2
  convert d using 1
  unfold modeWeight
  rw [show 1 + sinh r ^ 2 = cosh r ^ 2 by linarith only [sinh_sq r]]
  field_simp
  linear_combination 2*(cosh r)^6 * sinh_sq r

theorem modeIntegral : modeMass =
    arctan (sinh 1.48) + sinh 1.48 / (1 + sinh 1.48^2) := by
  rw [modeMass,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => modeDeriv r)
    (modeContinuous.intervalIntegrable _ _),modePrimitive,modePrimitive,sinh_neg,cosh_neg,
    arctan_neg,show 1 + sinh 1.48 ^ 2 = cosh 1.48 ^ 2 by linarith only [sinh_sq 1.48]]
  ring

private theorem bounds : 2.08265 ≤ sinh 1.48 ∧ sinh 1.48 ≤ 2.08266 := by
  have a : 2.095935 ≤ exp 0.74 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp 0.74 ≤ 2.095936 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 11 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have l := mul_self_le_mul_self (by norm_num) a
  have h := mul_self_le_mul_self (exp_pos _).le b
  rw [← exp_add,show (0.74:ℝ)+0.74=1.48 by norm_num] at l h
  have p := one_div_le_one_div_of_le (by norm_num) l
  have q := one_div_le_one_div_of_le (exp_pos _) h
  rw [sinh_eq,exp_neg,← one_div]
  constructor <;> linarith only [l,h,p,q]

private theorem lowerAtan : 1.12312 ≤ arctan (sinh 1.48) := by
  let f (x : ℝ) := arctan x - x + x^3/3 - x^5/5 + x^7/7
  have derivF (x : ℝ) : HasDerivAt f (x^8 / (1+x^2)) x := by
    have u := hasDerivAt_id' x
    convert ((((hasDerivAt_arctan x).sub u).add ((u.pow 3).div_const 3)).sub
      ((u.pow 5).div_const 5)).add ((u.pow 7).div_const 7) using 1
    field_simp
    ring
  have mono := monotone_of_hasDerivAt_nonneg derivF (fun x => by positivity)
  have p := mono (by norm_num : (0:ℝ) ≤ 0.35119)
  have m : arctan 1 + arctan 0.35119 ≤ arctan (sinh 1.48) := by
    rw [arctan_add (by norm_num : (1:ℝ)*0.35119 < 1)]
    exact arctan_strictMono.monotone (le_trans (by norm_num) bounds.1)
  rw [arctan_one] at m
  unfold f at p
  rw [arctan_zero] at p
  linarith only [pi_gt_d6,p,m]

theorem mode_lower : 1.51327 ≤ modeMass := by
  have r : 0.39019 ≤ sinh 1.48 / (1+sinh 1.48 ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [bounds.1,pow_le_pow_left₀ (by linarith only [bounds.1]) bounds.2 2]
  rw [modeIntegral]
  linarith only [lowerAtan,r]

#print axioms mode_lower
end
end Klein.Core
