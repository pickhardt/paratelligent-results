import RealCycles
import PeriodMovingChart

/-! # Elementary holomorphic differentials on any smooth monic quintic

On a local branch satisfying y² = P(x), the identity
P'(x) dx = 2 y dy extends dx/y across a simple zero. At infinity
the reciprocal polynomial has derivative one at the origin.
The two differentials transform there into −u du/v and −du/v,
so the same branch calculation applies.
-/
namespace Bolza.Geo.Quintic
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

theorem analytic_f (q : Quintic) (z : ℂ) : AnalyticAt ℂ q.f z := by
  obtain ⟨a,b,c,d,e,h⟩ := q.monic
  rw [funext h]
  fun_prop

theorem reciprocal_polynomial (q : Quintic) :
    ∃ a b c d e : ℂ, q.rev = fun u => u + a*u^2 + b*u^3 + c*u^4 + d*u^5 + e*u^6 := by
  obtain ⟨a,b,c,d,e,h⟩ := q.monic
  refine ⟨a,b,c,d,e,?_⟩
  funext u
  by_cases k : u = 0
  · simp [k,rev]
  have cancel (m n : ℕ) (eq : m+n=6) : u^6 * (u⁻¹)^n = u^m := by
    rw [← eq,pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero n k),mul_one]
  rw [rev,h]
  linear_combination cancel 1 5 rfl + a * cancel 2 4 rfl +
    b * cancel 3 3 rfl + c * cancel 4 2 rfl + d * cancel 5 1 rfl

theorem analytic_rev (q : Quintic) (z : ℂ) : AnalyticAt ℂ q.rev z := by
  obtain ⟨a,b,c,d,e,h⟩ := q.reciprocal_polynomial
  rw [h]
  fun_prop

theorem rev_deriv (q : Quintic) : deriv q.rev 0 = 1 := by
  obtain ⟨a,b,c,d,e,h⟩ := q.reciprocal_polynomial
  have k := (((((hasDerivAt_id' (0:ℂ)).add ((hasDerivAt_pow 2 0).const_mul a)).add
    ((hasDerivAt_pow 3 0).const_mul b)).add ((hasDerivAt_pow 4 0).const_mul c)).add
    ((hasDerivAt_pow 5 0).const_mul d)).add ((hasDerivAt_pow 6 0).const_mul e)
  rw [h,k.deriv]
  norm_num

/-- The extension is valid even when the parametrization ramifies. -/
theorem quotient_germ {P x y : ℂ → ℂ} {t : ℂ}
    (hol : ∀ z, AnalyticAt ℂ P z) (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (curve : ∀ᶠ s in 𝓝 t, y s ^ 2 = P (x s))
    (simple : P (x t) = 0 → deriv P (x t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → g s = deriv x s / y s := by
  by_cases branch : y t = 0
  · have d := simple (by rw [← curve.self_of_nhds,branch]; norm_num)
    have k : AnalyticAt ℂ (fun s => deriv P (x s)) t := (hol (x t)).deriv.comp hx
    refine ⟨fun s => 2 * deriv y s / deriv P (x s),
      (analyticAt_const.fun_mul hy.deriv).fun_div k d,?_⟩
    filter_upwards [hx.eventually_analyticAt,hy.eventually_analyticAt,
      curve.eventually_nhds,k.continuousAt.eventually_ne d] with s a b eq ne
    intro c
    have local_eq : (fun z => y z ^ 2) =ᶠ[𝓝 s] (P ∘ x) := eq
    have left := b.differentiableAt.hasDerivAt.pow 2
    have right := (hol (x s)).differentiableAt.hasDerivAt.comp s a.differentiableAt.hasDerivAt
    have e := left.unique (right.congr_of_eventuallyEq local_eq)
    norm_num at e
    rw [div_eq_div_iff ne c]
    linear_combination e
  · exact ⟨fun s => deriv x s / y s,hx.deriv.fun_div hy branch,
      Eventually.of_forall (fun _ _ => rfl)⟩

private theorem power_germ {P x y : ℂ → ℂ} {t : ℂ} (j : ℕ)
    (hol : ∀ z, AnalyticAt ℂ P z) (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (curve : ∀ᶠ s in 𝓝 t, y s ^ 2 = P (x s))
    (simple : P (x t) = 0 → deriv P (x t) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → g s = x s ^ j * deriv x s / y s := by
  obtain ⟨g,hg,e⟩ := quotient_germ hol hx hy curve simple
  refine ⟨fun s => x s ^ j * g s,(hx.pow j).fun_mul hg,?_⟩
  filter_upwards [e] with s es
  intro ne
  rw [es ne,mul_div_assoc]

theorem monomial_first (q : Quintic) (j : Fin 2) : q.FirstKind (fun z => z ^ j.val) := by
  constructor
  · intro x y t hx hy curve
    exact power_germ j.val q.analytic_f hx hy curve (q.simple _)
  · intro u v t hu hv curve hz
    obtain ⟨g,hg,e⟩ := power_germ (1-j.val) q.analytic_rev hu hv curve
      (by intro _; rw [hz,q.rev_deriv]; exact one_ne_zero)
    refine ⟨fun s => -g s,hg.neg,?_⟩
    filter_upwards [e,hu.eventually_analyticAt] with s h ds
    intro vne une
    rw [h vne]
    simp only [one_div]
    exact (PC.Parameters.reciprocal_form j.val j.isLt u (v s) s ds.differentiableAt une vne).symm

theorem elementary (q : Quintic) (i : Fin 2) :
    q.FirstKind (fun z => if i = 0 then 1 else z) := by
  have e : (fun z : ℂ => if i = 0 then 1 else z) = fun z => z ^ i.val := by
    funext z
    fin_cases i <;> simp
  rw [e]
  exact q.monomial_first i

#print axioms rev_deriv
#print axioms quotient_germ
#print axioms elementary
end
end Bolza.Geo.Quintic
