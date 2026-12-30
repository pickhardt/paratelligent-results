import EighteenGreen
import EighteenDensity
import EighteenMassBase

/-! # Recovering the normalized curvature errors from weak solutions

For each forcing, take a scalar solution and a divergence solution.
Their two Green identities control the gradient of their difference
and the residual. The even forcing uses the two equal-parity products.
The scalar inputs to the mass lemma are computed from these solutions. -/
namespace Bolza.Green
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

structure Solution (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  a : H
  b : L
  f : H
  h : H
  df : L
  dh : L
  scalar : Scalar a f df
  vector : Vector b h dh

namespace Solution
variable (s : Solution H L)

def residual := (s.a - (2:ℝ) • s.f) - (2:ℝ) • s.h

theorem gradient : ‖s.df - s.dh‖ ≤ 0.354*‖s.a‖ + ‖s.b‖ :=
  (norm_sub_le _ _).trans (add_le_add s.scalar.gradient s.vector.gradient)

theorem response : ‖s.residual‖ ≤ ‖s.a‖ + 0.708*‖s.b‖ :=
  (norm_sub_le _ _).trans (add_le_add s.scalar.contract s.vector.value)
end Solution

structure System (t z w : ℝ) where
  H : Type
  L : Type
  [nh : NormedAddCommGroup H]
  [ih : InnerProductSpace ℝ H]
  [nl : NormedAddCommGroup L]
  [il : InnerProductSpace ℝ L]
  u : ℝ
  g : ℝ
  G : ℝ
  s : ℝ
  plus : ℝ
  g₀ : 0 ≤ g
  s₀ : 0 ≤ s
  test : (1-0.535*0.04)/(1+0.535*0.04)*g^2 ≤
    0.535*u-2*(1-0.287*0.04^2)*u^2
  total : s*(1-0.535*t) ≤ 2*0.535*(1-0.535*t)+2*0.287*t
  linear : plus*(1-0.535*t) ≤ 2*0.535*z*(1-0.535*t)+2*0.287
  eOdd : H
  q : H
  dq : L
  quadratic : Scalar eOdd q dq
  split : ‖eOdd‖ ≤ 2*0.535*z*w
  grad : Solution H L
  full : Solution H L
  even : Solution H L
  aGrad : ‖grad.a - eOdd‖ ≤ G*t
  bGrad : ‖grad.b‖ ≤ s*g
  aFull : ‖full.a‖ ≤ G*t
  bFull : ‖full.b‖ ≤ s*g
  aEven : ‖even.a‖ ≤ G
  bEven : ‖even.b‖ ≤ plus*g + s*‖grad.df-grad.dh‖

namespace System
attribute [local instance] nh ih nl il
variable {t z w : ℝ} (a : System t z w)

def sourceNorm := ‖a.eOdd‖

def m2 := ‖a.eOdd - (2:ℝ) • a.q‖
def r := ‖a.full.residual‖
def rPlus := ‖a.even.residual‖

theorem norms : 0 ≤ a.rPlus ∧ 0 ≤ a.sourceNorm ∧ 0 ≤ a.r :=
  ⟨norm_nonneg _,norm_nonneg _,norm_nonneg _⟩

theorem m2_nonneg : 0 ≤ a.m2 := norm_nonneg _

theorem quadratic_bound : a.m2 ≤ a.sourceNorm := a.quadratic.contract

theorem gradient : ‖a.grad.df - a.grad.dh‖ ≤ 0.354*(‖a.eOdd‖+a.G*t)+a.s*a.g := by
  linarith only [a.grad.gradient,a.bGrad,a.aGrad,sub_le_iff_le_add.mp (norm_sub_norm_le a.grad.a a.eOdd)]

theorem error : a.r ≤ a.G*t + 0.708*a.s*a.g := by
  unfold r
  linarith only [a.full.response,a.aFull,a.bFull]

theorem evenError : a.rPlus ≤ a.G+0.708*(a.plus*a.g+a.s*‖a.grad.df-a.grad.dh‖) := by
  unfold rPlus
  linarith only [a.even.response,a.aEven,a.bEven]

#print axioms gradient
#print axioms error
#print axioms evenError
end System
end
end Bolza.Green
