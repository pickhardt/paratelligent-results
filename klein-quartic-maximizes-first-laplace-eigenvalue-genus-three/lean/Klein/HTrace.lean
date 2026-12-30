import GDTrial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The arclength source as a functional on H¹

Use the same quadratic test on the two half collars. A constant
multiplier of 42 suffices in Young's inequality after summing the 21
core integrals. We only need the weak one-dimensional integration by
parts formula, even at points where the potential has a crease. -/
namespace Klein.Core.Source
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 29000

def w : ℝ := 1.48
def I := Icc (0:ℝ) w
def φ (r : ℝ) := (1-r/w)^2
def dφ (r : ℝ) := -(2/w)*(1-r/w)
def cost (r : ℝ) := φ r ^ 2 + dφ r ^ 2/2
def prim (r : ℝ) := -(w/5)*(1-r/w)^5 - 2/(3*w)*(1-r/w)^3

theorem test (r : ℝ) : HasDerivAt φ (dφ r) r := by
  unfold φ dφ
  convert (((hasDerivAt_id' r).div_const w).const_sub 1).pow 2 using 1
  ring

theorem antideriv (r : ℝ) : HasDerivAt prim (cost r) r := by
  have q := ((hasDerivAt_id' r).div_const w).const_sub 1
  unfold prim cost φ dφ
  convert (((q.pow 5).const_mul (-(w/5))).sub ((q.pow 3).const_mul (2/(3*w)))) using 1
  unfold w
  ring

theorem cost_bound : (∫ r in I, cost r) ≤ 3/4 := by
  have c : Continuous cost := by unfold cost φ dφ; fun_prop
  rw [I,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [w] : 0 ≤ w),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => antideriv r) (c.intervalIntegrable _ _)]
  norm_num [prim,w]

/-- A(r) and B(r) integrate the potential and its outward normal
derivative along the old arclength parameter. -/
structure Half (m : ℝ) where
  A : ℝ → ℝ
  B : ℝ → ℝ
  H : ℝ → ℝ
  iH : IntegrableOn H I
  slices : ∀ᵐ r ∂volume.restrict I, 2*A r^2+B r^2 ≤ H r
  weak : ∀ f d : ℝ → ℝ, Continuous f → Continuous d →
    (∀ r, HasDerivAt f (d r) r) → f w = 0 →
    IntegrableOn (fun r => -(d r*A r + f r*B r)) I ∧
    (∫ r in I, -(d r*A r + f r*B r)) = f 0*m

theorem Half.trace {m : ℝ} (z : Half m) :
    84*m ≤ 1323 + ∫ r in I, z.H r := by
  have c : Continuous cost := by unfold cost φ dφ; fun_prop
  obtain ⟨int,h⟩ := z.weak φ dφ (by unfold φ; fun_prop) (by unfold dφ; fun_prop)
    test (by norm_num [φ,w])
  have i : IntegrableOn cost I := c.continuousOn.integrableOn_compact isCompact_Icc
  have q := integral_mono_ae (int.const_mul 84) ((i.const_mul 1764).add z.iH) (by
    filter_upwards [z.slices] with r hr
    change 84 * -(dφ r*z.A r + φ r*z.B r) ≤ 1764 * cost r + z.H r
    unfold cost
    linarith only [hr,sq_nonneg (42*φ r+z.B r),sq_nonneg (21*dφ r+z.A r)])
  simp only [Pi.add_apply] at q
  rw [integral_add (i.const_mul 1764) z.iH,integral_const_mul,integral_const_mul,h,
    show φ 0 = 1 by norm_num [φ],one_mul] at q
  linarith only [q,cost_bound]

structure Trace (L E : ℝ) where
  m : ℕ → ℝ
  plus : ∀ i, i ∈ range 21 → Half (m i)
  minus : ∀ i, i ∈ range 21 → Half (m i)
  source : ∑ i ∈ range 21, m i = E
  lengths : L ≤ 3.936
  embedded : ∀ i (hi : i ∈ range 21),
    (∫ r in I, (plus i hi).H r) + (∫ r in I, (minus i hi).H r) ≤ L*E

theorem Trace.bound {L E : ℝ} (z : Trace L E) (pos : 0 ≤ E) : E ≤ 26^2 := by
  have h (i : ℕ) (hi : i ∈ range 21) : 168*z.m i ≤ 2646+L*E := by
    linarith only [(z.plus i hi).trace,(z.minus i hi).trace,z.embedded i hi]
  have t := sum_le_sum h
  rw [← mul_sum,z.source,sum_const,card_range,nsmul_eq_mul] at t
  norm_num at t
  linarith only [t,mul_le_mul_of_nonneg_right z.lengths pos]

#print axioms Trace.bound
end
end Klein.Core.Source
