import QRTaylor
import QCAdjoint

/-! The two points of X = 0 and the canonical coefficients there.
The coordinates are (x(t),t,1) at P and (t,1,x(t)) at Q. In both
cases the multiplier from the residue formula is -1/(1+3 t x²).
The pole orders of a quadratic differential divided by the square
of the first canonical section are at most six and two. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000
open Symmetry.Canonical Jets

theorem flex_support {p : Triple} (hp : p ≠ 0) (h : klein p = 0)
    (hX : p 0 = 0) : (p 1 = 0 ∧ p 2 ≠ 0) ∨ (p 2 = 0 ∧ p 1 ≠ 0) := by
  have k (u : p 1 = 0) (v : p 2 = 0) : False := by
    apply hp
    funext i
    fin_cases i <;> assumption
  simp [klein,hX] at h
  rcases h with u|v
  · exact .inl ⟨u,k u⟩
  · exact .inr ⟨v,fun u => k u v⟩

structure Flex where
  x : Jets.F
  holo : Hol x
  curve : ∀ᶠ t in 𝓝 (0:ℂ), x t + t^3 + t*(x t)^3 = 0

namespace Flex
variable (p : Flex)
def den (t : ℂ) := 1 + 3*t*p.x t^2
def factor (t : ℂ) := 1 + t*p.x t^2
def lam (t : ℂ) := -1 / p.den t
def P (t : ℂ) : Triple := ![p.x t,t,1]
def Q (t : ℂ) : Triple := ![t,1,p.x t]
def first (t : ℂ) := p.lam t * p.x t
def second (t : ℂ) := p.lam t * t
def weightP (t : ℂ) := -(p.den t * p.factor t^2)
def weightQ (t : ℂ) := -p.den t

theorem den_holo : Hol p.den :=
  analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_mul (p.holo.fun_pow 2))

theorem factor_holo : Hol p.factor :=
  analyticAt_const.fun_add (analyticAt_id.fun_mul (p.holo.fun_pow 2))

theorem lam_holo : Hol p.lam :=
  analyticAt_const.fun_div p.den_holo (by simp [den])

theorem weightP_holo : Hol p.weightP := (p.den_holo.fun_mul (p.factor_holo.fun_pow 2)).fun_neg
theorem weightQ_holo : Hol p.weightQ := p.den_holo.fun_neg

theorem at_zero : p.x 0 = 0 := by simpa using p.curve.self_of_nhds

theorem invertible : ∀ᶠ t in 𝓝 (0:ℂ), p.den t ≠ 0 ∧ p.factor t ≠ 0 :=
  (p.den_holo.continuousAt.eventually_ne (by simp [den])).and
    (p.factor_holo.continuousAt.eventually_ne (by simp [factor]))

theorem cubic : ∀ᶠ t in 𝓝 (0:ℂ), p.x t * p.factor t = - t^3 := by
  filter_upwards [p.curve] with t ht
  unfold factor
  linear_combination ht

theorem order_three : ∃ u, Hol u ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), p.first t = t^3 * u t := by
  refine ⟨fun t => -p.lam t / p.factor t,
    p.lam_holo.fun_neg.fun_div p.factor_holo (by simp [factor]),
    by simp [lam,den,factor],?_⟩
  filter_upwards [p.cubic,p.invertible] with t e hi
  rw [first,← mul_div_assoc,eq_div_iff hi.2,mul_assoc,e]
  ring

theorem order_one : ∃ u, Hol u ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), p.second t = t * u t :=
  ⟨p.lam,p.lam_holo,by simp [lam,den],Eventually.of_forall (fun _ => mul_comm _ _)⟩

theorem clearP : ∀ᶠ t in 𝓝 (0:ℂ), p.weightP t * p.first t ^ 2 = t^6 * p.lam t := by
  filter_upwards [p.cubic,p.invertible] with t e hi
  simp only [weightP,first,lam]
  have hd := hi.1
  field_simp
  linear_combination p.den t^2 * (p.x t * p.factor t - t^3)*e

theorem clearQ : ∀ᶠ t in 𝓝 (0:ℂ), p.weightQ t * p.second t ^ 2 = t^2 * p.lam t := by
  filter_upwards [p.invertible] with t hi
  simp only [weightQ,second,lam]
  have hd := hi.1
  field_simp
  ring

theorem unit : ∀ᶠ t in 𝓝 (0:ℂ), p.lam t ≠ 0 := p.lam_holo.continuousAt.eventually_ne
  (by simp [lam,den])

end Flex
#print axioms Flex.order_three
#print axioms Flex.clearP
end
end Klein.Stability.Tiles.Triangulation
