import PeriodNormRegular
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! At each branch point of y² = P(x) replace dx/y by 2 dy/P'(x).
In the second chart the reciprocal quintic has a simple zero at the
origin. Both monic differentials are regular there as well. -/
namespace Bolza.PC.Parameters
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable (a : Parameters)

private theorem extend (P : ℂ → ℂ) (hP : ∀ z, AnalyticAt ℂ P z)
    (j : ℕ) (x y : ℂ → ℂ) (t : ℂ) (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (he : ∀ᶠ s in 𝓝 t, y s ^ 2 = P (x s))
    (hr : P (x t) = 0 → deriv P (x t) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f t ∧ ∀ᶠ s in 𝓝 t, y s ≠ 0 → f s = (x s)^j * deriv x s / y s := by
  by_cases p : y t = 0
  · have d := hr (by rw [← he.self_of_nhds,p]; norm_num)
    have k : AnalyticAt ℂ (fun s => deriv P (x s)) t := (hP (x t)).deriv.comp hx
    refine ⟨fun s => 2 * x s ^ j * deriv y s / deriv P (x s),?_,?_⟩
    · exact ((analyticAt_const.fun_mul (hx.pow j)).fun_mul hy.deriv).fun_div k d
    filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt,
      eventually_eventually_nhds.mpr he,k.continuousAt.eventually_ne d] with s u v e f
    intro c
    have eq : (fun z => y z ^ 2) =ᶠ[𝓝 s] (P ∘ x) := e
    have h1 := v.differentiableAt.hasDerivAt.pow 2
    have h2 := (hP (x s)).differentiableAt.hasDerivAt.comp s u.differentiableAt.hasDerivAt
    have id := h1.unique (h2.congr_of_eventuallyEq eq)
    norm_num at id
    rw [div_eq_div_iff f c]
    linear_combination (x s ^ j) * id
  · refine ⟨fun s => x s ^ j * deriv x s / y s,
      ((hx.pow j).fun_mul hx.deriv).fun_div hy p,?_⟩
    exact Eventually.of_forall (fun _ _ => rfl)

theorem affine (j : ℕ) (x y : ℂ → ℂ) (t : ℂ)
    (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (he : ∀ᶠ s in 𝓝 t, y s ^ 2 = a.poly 1 (x s)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f t ∧ ∀ᶠ s in 𝓝 t, y s ≠ 0 → f s = (x s)^j * deriv x s / y s :=
  extend (a.poly 1) (by intro z; unfold poly; fun_prop) j x y t hx hy he
    (a.regular 1 (x t) (by norm_num))

def reciprocal (u : ℂ) := u - u^5 + a.b*u^3 + a.c*u^4 + a.e*u^6

theorem reciprocal_eq {u : ℂ} (hu : u ≠ 0) :
    a.reciprocal u = u^6 * a.poly 1 (u⁻¹) := by
  unfold poly reciprocal
  field_simp
  ring

theorem reciprocal_deriv : deriv a.reciprocal 0 = 1 := by
  have h := (((((hasDerivAt_id' (0:ℂ)).sub (hasDerivAt_pow 5 0)).add
    ((hasDerivAt_pow 3 0).const_mul a.b)).add ((hasDerivAt_pow 4 0).const_mul a.c)).add
    ((hasDerivAt_pow 6 0).const_mul a.e))
  unfold reciprocal
  rw [h.deriv]
  norm_num

/-- x=1/u, y=v/u³, so xʲ dx/y = −u^(1−j) du/v for j=0,1. -/
theorem reciprocal_form (j : ℕ) (hj : j < 2) (u : ℂ → ℂ) (v t : ℂ)
    (hd : DifferentiableAt ℂ u t) (hu : u t ≠ 0) (hv : v ≠ 0) :
    ((u t)⁻¹)^j * deriv (fun z => (u z)⁻¹) t / (v / (u t)^3) =
      -((u t)^(1-j) * deriv u t / v) := by
  rw [(hd.hasDerivAt.inv hu).deriv]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num <;> field_simp <;> ring

theorem infinity_chart (j : ℕ) (x y : ℂ → ℂ) (t : ℂ)
    (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (he : ∀ᶠ s in 𝓝 t, y s ^ 2 = a.reciprocal (x s)) (hu : x t = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f t ∧ ∀ᶠ s in 𝓝 t, y s ≠ 0 → f s = (x s)^j * deriv x s / y s :=
  extend a.reciprocal (by intro z; unfold reciprocal; fun_prop) j x y t hx hy he
    (by intro _; rw [hu,a.reciprocal_deriv]; exact one_ne_zero)

#print axioms affine
#print axioms reciprocal_form
#print axioms infinity_chart
end
end Bolza.PC.Parameters
