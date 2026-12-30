import SixteenPhase
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! # Integrating the phase in a weighted norm

Write θ(x) = exp(2x) u(x). To take ordinary two-sided derivatives
at 0 and 1, extend u constantly beyond the endpoints before integrating.
The fixed point equation is imposed only on the unit interval. -/
namespace Bolza.Tube.Shooting
open Set MeasureTheory Real
noncomputable section
set_option maxHeartbeats 1600000
abbrev I := Set.Icc (0:ℝ) 1
abbrev Space := C(I,ℝ)

def lift (u : Space) (x : ℝ) := exp (2*x) * u (projIcc 0 1 zero_le_one x)

theorem lift_cont (u : Space) : Continuous (lift u) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
    (u.continuous.comp continuous_projIcc)

def primitive (k : ℝ) (u : Space) (x : ℝ) :=
  ∫ t in (0:ℝ)..x, rate k t (lift u t)

theorem primitive_deriv (k : ℝ) (u : Space) (x : ℝ) :
    HasDerivAt (primitive k u) (rate k x (lift u x)) x := by
  have c := rate_cont k (lift_cont u)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem primitive_cont (k : ℝ) (u : Space) : Continuous (primitive k u) :=
  continuous_iff_continuousAt.mpr (fun x => (primitive_deriv k u x).continuousAt)

def step (k : ℝ) (u : Space) : Space :=
  ⟨fun x => primitive k u x / exp (2*(x:ℝ)),
    ((primitive_cont k u).comp continuous_subtype_val).div
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
      (fun _ => (exp_pos _).ne')⟩

theorem fixed {k : ℝ} {u : Space} (h : Function.IsFixedPt (step k) u)
    (x : ℝ) (hx : x ∈ I) : primitive k u x = lift u x := by
  have e : primitive k u x / exp (2*x) = u ⟨x,hx⟩ :=
    congrArg (fun f : Space => f ⟨x,hx⟩) h
  rw [lift, projIcc_of_mem zero_le_one hx, ← e, mul_div_cancel₀ _ (exp_pos _).ne']

def phase {k : ℝ} {u : Space} (h : Function.IsFixedPt (step k) u) : Phase k where
  θ := primitive k u
  cont := primitive_cont k u
  init := by simp only [primitive, intervalIntegral.integral_same]
  ode x hx := by rw [fixed h x hx]; exact primitive_deriv k u x

theorem lift_dist (u v : Space) (t : ℝ) :
    |lift u t - lift v t| ≤ exp (2*t) * dist u v := by
  rw [lift, lift, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (exp_nonneg _)

end
end Bolza.Tube.Shooting
