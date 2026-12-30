import PeriodGraphInfinity
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.LinearCombination

/-! On the affine chart all monic forms are regular. At a branch
point 2 dy / (5x⁴ - 1) is the analytic continuation of dx / y. -/
namespace Bolza.PC
open Filter Topology
noncomputable section
set_option maxHeartbeats 1700000

def FiniteRegular (h : ℕ) : Prop :=
  ∀ (x y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ x t → AnalyticAt ℂ y t →
    (∀ᶠ s in 𝓝 t, y s ^ 2 = x s ^ 5 - x s) →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → f s = (x s)^h * deriv x s / y s

private theorem no_multiple {z : ℂ} (h : z^5 - z = 0) : 5*z^4 - 1 ≠ 0 := by
  intro h0
  have e : z = 0 := by
    linear_combination (z/4) * h0 - (5/4) * h
  rw [e] at h0
  norm_num at h0

theorem finite_regular (h : ℕ) : FiniteRegular h := by
  intro x y t hx hy he
  by_cases p : y t = 0
  · have z : x t ^ 5 - x t = 0 := by rw [← he.self_of_nhds,p]; norm_num
    have k : AnalyticAt ℂ (fun s => 5 * x s ^ 4 - 1) t :=
      (analyticAt_const.fun_mul (hx.pow 4)).fun_sub analyticAt_const
    have d := no_multiple z
    refine ⟨fun s => 2 * x s ^ h * deriv y s / (5*x s ^ 4 - 1),?_,?_⟩
    · exact ((analyticAt_const.fun_mul (hx.pow h)).fun_mul hy.deriv).fun_div k d
    filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt,
      eventually_eventually_nhds.mpr he,k.continuousAt.eventually_ne d] with s a b e f
    intro c
    have eq : (fun u => y u ^ 2) =ᶠ[𝓝 s] (fun u => x u ^ 5 - x u) := e
    have h1 := b.differentiableAt.hasDerivAt.pow 2
    have h2 := (a.differentiableAt.hasDerivAt.pow 5).sub a.differentiableAt.hasDerivAt
    have id := h1.unique (h2.congr_of_eventuallyEq eq)
    norm_num at id
    rw [div_eq_div_iff f c]
    linear_combination (x s ^ h) * id
  · refine ⟨fun s => x s ^ h * deriv x s / y s,
      ((hx.pow h).fun_mul hx.deriv).fun_div hy p,?_⟩
    exact Eventually.of_forall (fun _ _ => rfl)

#print axioms finite_regular
end
end Bolza.PC
