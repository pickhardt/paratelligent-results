import HRepeated
import EighteenBranchChain
import FifteenFrame

/-! # Covariant jets in an inverse uniformizing coordinate

If a holomorphic one-form has coefficient f in the affine chart and
F in the disk, then f = Z' (F ∘ Z). Covariant differentiation with
connection Z''/Z' cancels the extra terms from the product rule at
every order. The equality is local, so it applies on either sheet. -/
namespace Bolza.Crossing
open Filter Topology Projective Bracket
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem pull_jet {F f Z : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Z z) (n : deriv Z z ≠ 0)
    (a : AnalyticAt ℂ F (Z z))
    (e : f =ᶠ[𝓝 z] fun t => deriv Z t * F (Z t)) (r : ℕ) :
    D (connection Z) f r =ᶠ[𝓝 z] fun t => deriv Z t ^ (r+1) * repeated F r (Z t) := by
  induction r with
  | zero => simpa only [D,repeated,Nat.zero_add,pow_one] using e
  | succ r ih =>
    filter_upwards [h.eventually_analyticAt,h.deriv.continuousAt.eventually_ne n,
      h.continuousAt.eventually a.eventually_analyticAt,ih.eventuallyEq_nhds] with t b d u eq
    have c := ((repeated_analytic u r).differentiableAt.hasDerivAt.comp t
      b.differentiableAt.hasDerivAt)
    have p := ((b.deriv.differentiableAt.hasDerivAt.pow (r+1)).mul c)
    have g := (p.congr_of_eventuallyEq eq).deriv
    simp only [D]
    rw [g,eq.self_of_nhds,connection,repeated]
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring

theorem jet_linear {Γ f g : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Γ z)
    (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z) (v w : ℂ) (r : ℕ) :
    D Γ (fun u => v*f u + w*g u) r =ᶠ[𝓝 z]
      fun t => v * D Γ f r t + w * D Γ g r t := by
  induction r with
  | zero => exact EventuallyEq.rfl
  | succ r ih =>
    filter_upwards [a.eventually_analyticAt,b.eventually_analyticAt,h.eventually_analyticAt,
      ih.eventuallyEq_nhds] with t i j k eq
    have d := (((analytic_D _ _ i k r).differentiableAt.hasDerivAt.const_mul v).add
      ((analytic_D _ _ j k r).differentiableAt.hasDerivAt.const_mul w))
    simp only [D]
    rw [(d.congr_of_eventuallyEq eq).deriv,eq.self_of_nhds]
    ring
end
end Bolza.Crossing
