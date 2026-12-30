import FourteenBracketInvariant

/-! Recovery of the alternating bracket directly from D_{r+1} =
D_r′ − (r+1)Γ D_r applied to the coefficients 1/y and x/y on a
regular local branch. -/
namespace Bolza.Bracket
noncomputable section
open Filter Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable (p : Quintic) (Γ y f : ℂ → ℂ) {x : ℂ}

def D : ℕ → ℂ → ℂ
  | 0 => f
  | r+1 => fun z => deriv (D r) z - ((r:ℂ)+1) * Γ z * D r z

theorem analytic_D (hf : AnalyticAt ℂ f x) (hΓ : AnalyticAt ℂ Γ x) (r : ℕ) :
    AnalyticAt ℂ (D Γ f r) x := by
  induction r with
  | zero => rw [D]; exact hf
  | succ r ih =>
    rw [D]
    exact ih.deriv.fun_sub (((analyticAt_const.fun_mul hΓ)).fun_mul ih)

def Branch (x : ℂ) : Prop :=
  AnalyticAt ℂ y x ∧ y x ≠ 0 ∧ ∀ᶠ z in 𝓝 x, y z ^ 2 = p.eval z

theorem branch_near (h : Branch p y x) : ∀ᶠ z in 𝓝 x, Branch p y z := by
  filter_upwards [h.1.eventually_analyticAt,h.1.continuousAt.eventually_ne h.2.1,
    h.2.2.eventually_nhds] with z ha hn he
  exact ⟨ha, hn, he⟩

theorem branch_deriv (h : Branch p y x) :
    p.eval x * deriv y x = 1/2 * p1 p x * y x := by
  have e : p.eval =ᶠ[𝓝 x] (fun z => y z ^ 2) := EventuallyEq.symm h.2.2
  have d := ((h.1.differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq e).unique (dp p x)
  rw [← h.2.2.self_of_nhds,← d]
  norm_num
  ring

theorem times_pow (v : ℂ) (r : ℕ) : v * ((r:ℂ) * v^(r-1)) = (r:ℂ) * v^r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem clear_D (hf : AnalyticAt ℂ f x) (hΓ : AnalyticAt ℂ Γ x) (hy : Branch p y x) (r : ℕ) :
    ordinary p (scaled p Γ) f r x = y x * p.eval x ^ r * D Γ (fun z => f z / y z) r x := by
  induction r generalizing x with
  | zero =>
    rw [ordinary,D]
    rw [pow_zero,mul_one]
    exact (mul_div_cancel₀ _ hy.2.1).symm
  | succ r ih =>
    have e : ordinary p (scaled p Γ) f r =ᶠ[𝓝 x]
        (fun z => y z * p.eval z ^ r * D Γ (fun w => f w / y w) r z) := by
      filter_upwards [hf.eventually_analyticAt,hΓ.eventually_analyticAt,branch_near p y hy]
        with z he hd hb
      exact ih he hd hb
    have d := (analytic_D Γ _ (hf.fun_div hy.1 hy.2.1) hΓ r).differentiableAt.hasDerivAt
    have v := ((hy.1.differentiableAt.hasDerivAt.mul ((dp p x).pow r)).mul d).congr_of_eventuallyEq e
    rw [ordinary,D]
    simp only [e.self_of_nhds,v.deriv,scaled,pow_succ]
    linear_combination
      (p.eval x ^ r * D Γ (fun w => f w / y w) r x) * branch_deriv p y hy +
      (y x * p1 p x * D Γ (fun w => f w / y w) r x) * times_pow (p.eval x) r


def localBracket (j : ℕ) (x : ℂ) :=
  ∑ r ∈ Finset.range (j+1), (-1:ℂ)^r * (Nat.choose (j+1) r:ℂ) *
    (Nat.choose (j+1) (j-r):ℂ) *
    D Γ (fun z => 1 / y z) r x * D Γ (fun z => z / y z) (j-r) x

theorem clear_bracket (hΓ : AnalyticAt ℂ Γ x) (hy : Branch p y x) (j : ℕ) :
    raw p (scaled p Γ) j x = p.eval x ^ (j+1) * localBracket Γ y j x := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x := analyticAt_const
  have hi : AnalyticAt ℂ id x := analyticAt_id
  unfold raw localBracket
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr' := Finset.mem_range.mp hr
  have e : p.eval x ^ (j+1) = p.eval x ^ r * p.eval x ^ (j-r) * y x ^ 2 := by
    rw [hy.2.2.self_of_nhds,pow_succ,← pow_add,Nat.add_sub_of_le (by omega : r ≤ j)]
  rw [clear_D p Γ y _ hc hΓ hy,clear_D p Γ y _ hi hΓ hy,e]
  simp only [id_eq]
  ring

theorem Branch.regular (h : Branch p y x) : p.eval x ≠ 0 := by
  rw [← h.2.2.self_of_nhds]
  exact pow_ne_zero 2 h.2.1

theorem local_third (hΓ : AnalyticAt ℂ Γ x) (hy : Branch p y x)
    (hS : Schwarzian p Γ x) :
    p.eval x ^ 2 * localBracket Γ y 3 x = (-40)*(p.σ*x^2 + p.τ*x + p.υ) := by
  have h := invariant_three p _ (riccati_of_schwarzian p Γ hS)
  rw [third, clear_bracket p Γ y hΓ hy] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (Branch.regular p y hy))
  linear_combination h

theorem local_fifth (hΓ : AnalyticAt ℂ Γ x) (hy : Branch p y x)
    (hS : Schwarzian p Γ x) :
    p.eval x ^ 3 * localBracket Γ y 5 x = p.n4*x^4 + p.n3*x^3 + p.n2*x^2 + p.n1*x + p.n0 := by
  have h := invariant_five p _ (riccati_of_schwarzian p Γ hS)
  rw [fifth, clear_bracket p Γ y hΓ hy] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 (Branch.regular p y hy))
  linear_combination h

#print axioms clear_D
#print axioms clear_bracket
#print axioms local_third
#print axioms local_fifth
end
end Bolza.Bracket
