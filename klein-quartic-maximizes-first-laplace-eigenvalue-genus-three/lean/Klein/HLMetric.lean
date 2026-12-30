import GLPoint
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Compact

/-! In an orthonormal coframe the change of coframe is the positive
scale times I plus the traceless Beltrami shear. Solve the pullback
of a covector and compute its squared norm times the Jacobian. -/
namespace Klein.Stability
open Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 19000

theorem shear_sq (m w : ℂ) : shear m (shear m w) = (‖m‖^2:ℝ) * w := by
  unfold shear
  rw [map_mul,starRingEnd_self_apply,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem covector {m v w : ℂ} {s : ℝ} (hm : ‖m‖ < 1)
    (pull : v = (s:ℂ)*(w + shear m w)) :
    s^2*(1-‖m‖^2)*‖w‖^2 = energy m v := by
  have d : 0 < 1-‖m‖^2 := by nlinarith [norm_nonneg m]
  have h : v - shear m v = Complex.ofReal (s*(1-‖m‖^2))*w := by
    rw [pull]
    have u : ∀ z, shear m ((s:ℂ)*z) = (s:ℂ)*shear m z := by
      intro z
      unfold shear
      rw [map_mul,Complex.conj_ofReal]
      ring
    have e : shear m (w + shear m w) = shear m w + shear m (shear m w) := by
      unfold shear
      rw [map_add,mul_add]
    rw [u,e,shear_sq]
    push_cast
    ring
  unfold energy
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    eq_div_iff d.ne']
  ring

variable {S : Type} [TopologicalSpace S]

/-- Curvature transport for the Codazzi coframe, followed by the
uniformization equation with the divergence-of-gradient Laplacian. -/
structure Metric (m : S → ℂ) where
  u : S → ℝ
  continuous : Continuous u
  lap : S → ℝ
  curvature : S → ℝ
  transport : ∀ z, curvature z * (1-‖m z‖^2) = -1
  equation : ∀ z, lap z = curvature z + exp (u z)^2
  minimum : ∀ z, (∀ y, u z ≤ u y) → 0 ≤ lap z

variable {m : S → ℂ} (a : Metric m)

def Metric.jac (x : S) := exp (a.u x)^2 * (1-‖m x‖^2)

theorem Metric.lower [CompactSpace S] (hm : ∀ x, ‖m x‖ < 1) (x : S) :
    1 ≤ exp (a.u x)^2 := by
  obtain ⟨z,_,small⟩ := isCompact_univ.exists_isMinOn ⟨x,Set.mem_univ x⟩ a.continuous.continuousOn
  have l := a.minimum z (fun y => small (Set.mem_univ y))
  rw [a.equation] at l
  have p : 0 < 1-‖m z‖^2 := by nlinarith [hm z,norm_nonneg (m z)]
  have h : 1 ≤ exp (a.u z)^2 := by
    linarith only [a.transport z,mul_nonneg l p.le,mul_nonneg (sq_nonneg (exp (a.u z)))
      (sq_nonneg ‖m z‖)]
  exact h.trans (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (small (Set.mem_univ x))) 2)
#print axioms covector
#print axioms Metric.lower
end
end Klein.Stability
