import SixteenRate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Pi.Bounds

/-! # A phase reaching π exactly at the right endpoint

The phase rate differs from k by at most 0.8. The mean value theorem
bounds the endpoint phase and every secant slope by the same two
constants. The endpoint phases at k = 2 and k = 4 bracket π, and
the selected phase is strictly increasing throughout the interval. -/
namespace Bolza.Tube
open Set Real

theorem Phase.secant {k : ℝ} (p : Phase k) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    |(p.θ b - p.θ a) / (b - a) - k| ≤ 0.8 := by
  obtain ⟨x,_,h⟩ := exists_hasDerivAt_eq_slope p.θ (fun x => rate k x (p.θ x))
    hab p.cont.continuousOn
    (fun x hx => p.ode x ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩)
  exact h ▸ rate_bound k x (p.θ x)

theorem Phase.endpoint {k : ℝ} (p : Phase k) : |p.θ 1 - k| ≤ 0.8 := by
  simpa only [p.init, sub_zero, div_one] using
    p.secant (a := 0) (b := 1) le_rfl le_rfl zero_lt_one

theorem Phase.increasing {k : ℝ} (p : Phase k) (hk : 2 ≤ k) :
    StrictMonoOn p.θ (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have hs := (abs_le.mp (p.secant ha.1 hb.2 hab)).1
  have pos : 0 < (p.θ b - p.θ a) / (b - a) := by linarith only [hk, hs]
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hab)).mp pos)

theorem shoot (p : ∀ k, Phase k) (h : Continuous (fun k => (p k).θ 1)) :
    ∃ k : ℝ, 0 < k ∧ (p k).θ 1 = Real.pi ∧ StrictMonoOn (p k).θ (Set.Icc (0:ℝ) 1) := by
  have hπ : π ∈ Icc ((p 2).θ 1) ((p 4).θ 1) := by
    constructor
    · linarith only [(abs_le.mp (p 2).endpoint).2, Real.pi_gt_three]
    · linarith only [(abs_le.mp (p 4).endpoint).1, Real.pi_lt_d2]
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 4) h.continuousOn hπ
  exact ⟨k,lt_of_lt_of_le (by norm_num) hk.1,eq,(p k).increasing hk.1⟩

#print axioms shoot
end Bolza.Tube
