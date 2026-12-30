import PeriodMovingRegular
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Regularity of the two holomorphic differentials on the entire moving
curve. The equation in the reciprocal chart uses u=1/x and v=y/x³.
In this chart xʲ dx/y becomes −u^(1−j) du/v for j=0,1. -/
namespace Bolza.PC.Parameters
open Filter Topology
noncomputable section
set_option maxHeartbeats 1700000

variable (a : Parameters)

theorem overlap {x y : ℂ} (hx : x ≠ 0) (he : y^2 = a.poly 1 x) :
    (y/x^3)^2 = a.reciprocal (1/x) := by
  rw [div_pow,he, one_div, a.reciprocal_eq (inv_ne_zero hx), inv_inv, inv_pow,
      ← pow_mul, show (3*2:ℕ) = 6 by rfl, div_eq_mul_inv, mul_comm]

/-- A coefficient for f(x) dx/y, with analytic extension tested on
all local analytic parametrizations, including those at infinity. -/
structure RegularForm (f : ℂ → ℂ) : Prop where
  affine : ∀ (x y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ x t → AnalyticAt ℂ y t →
    (∀ᶠ s in 𝓝 t, y s ^ 2 = a.poly 1 (x s)) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → g s = f (x s) * deriv x s / y s
  infinity : ∀ (u v : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ u t → AnalyticAt ℂ v t →
    (∀ᶠ s in 𝓝 t, v s ^ 2 = a.reciprocal (u s)) → u t = 0 →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, v s ≠ 0 → u s ≠ 0 →
        g s = f (1 / u s) * deriv (fun r => 1 / u r) s / (v s / u s^3)

theorem moving_form (j : Fin 2) : a.RegularForm (fun z => z^j.val) := by
  refine ⟨a.affine j.val, ?_⟩
  intro u v t hu hv he hz
  obtain ⟨g,hg,eg⟩ := a.infinity_chart (1-j.val) u v t hu hv he hz
  refine ⟨fun s => -g s,hg.neg,?_⟩
  filter_upwards [eg,hu.eventually_analyticAt] with s eq ds
  intro hv' hu'
  rw [eq hv']
  simp only [one_div]
  exact (reciprocal_form j.val j.isLt u (v s) s ds.differentiableAt hu' hv').symm

#print axioms overlap
#print axioms moving_form
end
end Bolza.PC.Parameters
