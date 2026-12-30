import EighteenBranchPullback

/-! # Independence of the Schwarzian from the choice of local lift

A fractional linear change of the target has zero Schwarzian.
Allow independent uniformizers on each punctured coordinate germ. -/
namespace Bolza.Projective
open Filter Topology
noncomputable section
set_option maxHeartbeats 2300000

structure Fractional where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  invertible : a*d-b*c ≠ 0

namespace Fractional
variable (g : Fractional)

def act (u : ℂ) := (g.a*u + g.b)/(g.c*u + g.d)

theorem analytic {u : ℂ} (h : g.c*u + g.d ≠ 0) : AnalyticAt ℂ g.act u := by
  exact AnalyticAt.fun_div (𝕜:=ℂ) (x:=u) (f:=fun t => g.a*t+g.b) (g:=fun t => g.c*t+g.d)
    (by fun_prop) (by fun_prop) h

private theorem linear (a b u : ℂ) :
    HasDerivAt (fun t : ℂ => a*t+b) a u := by
  simpa only [mul_one] using (((hasDerivAt_id' u).const_mul a).add_const b)

theorem derivative {u : ℂ} (h : g.c*u + g.d ≠ 0) :
    deriv g.act u = (g.a*g.d-g.b*g.c)/(g.c*u+g.d)^2 := by
  have d := (linear g.a g.b u).div (linear g.c g.d u) h
  exact d.deriv.trans (by ring)

theorem nonzero {u : ℂ} (h : g.c*u + g.d ≠ 0) : deriv g.act u ≠ 0 := by
  rw [g.derivative h]
  exact div_ne_zero g.invertible (pow_ne_zero _ h)

theorem logDerivative {u : ℂ} (h : g.c*u + g.d ≠ 0) :
    connection g.act u = (-2*g.c)/(g.c*u+g.d) := by
  have e : deriv g.act =ᶠ[𝓝 u] (fun t => (g.a*g.d-g.b*g.c)/(g.c*t+g.d)^2) := by
    filter_upwards [(linear g.c g.d u).continuousAt.eventually_ne h] with t ht
    exact g.derivative ht
  have q := (hasDerivAt_const u (g.a*g.d-g.b*g.c)).div
    ((linear g.c g.d u).pow 2) (pow_ne_zero 2 h)
  unfold connection
  rw [e.deriv_eq.trans q.deriv,g.derivative h]
  norm_num
  have inv := g.invertible
  field_simp
  ring

theorem zero {u : ℂ} (h : g.c*u + g.d ≠ 0) : schwarz g.act u = 0 := by
  have e : connection g.act =ᶠ[𝓝 u] (fun t => (-2*g.c)/(g.c*t+g.d)) := by
    filter_upwards [(linear g.c g.d u).continuousAt.eventually_ne h] with t ht
    exact g.logDerivative ht
  have q := (hasDerivAt_const u (-2*g.c)).div (linear g.c g.d u) h
  unfold schwarz
  rw [e.deriv_eq.trans q.deriv,g.logDerivative h]
  field_simp
  ring

theorem invariant {Z z : ℂ → ℂ} {t : ℂ} (e : Z =ᶠ[𝓝 t] g.act ∘ z)
    (az : AnalyticAt ℂ z t) (nz : deriv z t ≠ 0) (h : g.c*z t + g.d ≠ 0) :
    schwarz Z t = schwarz z t := by
  rw [schwarz_change e (g.analytic h) az (g.nonzero h) nz,g.zero h,zero_mul,add_zero]

end Fractional

/-- Local lifts may differ from the upstairs chart by a Möbius map. -/
def LiftedParameter (S x : ℂ → ℂ) : Prop :=
  ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ deriv Z 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ (z : ℂ → ℂ) (g : Fractional), AnalyticAt ℂ z (x t) ∧
      deriv z (x t) ≠ 0 ∧ g.c*z (x t)+g.d ≠ 0 ∧ Z =ᶠ[𝓝 t] (g.act ∘ z) ∘ x ∧
      S (x t) = schwarz z (x t)

theorem LiftedParameter.parameter {S x : ℂ → ℂ} (h : LiftedParameter S x) :
    BranchParameter S x := by
  obtain ⟨Z,a,b,e⟩ := h
  refine ⟨Z,a,b,?_⟩
  filter_upwards [e] with t u
  obtain ⟨z,g,az,nz,hg,w,v⟩ := u
  refine ⟨g.act ∘ z,(g.analytic hg).comp az,?_,w,?_⟩
  · rw [((g.analytic hg).differentiableAt.hasDerivAt.comp (x t)
      az.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero (g.nonzero hg) nz
  · exact v.trans (g.invariant (Z:=g.act ∘ z) EventuallyEq.rfl az nz hg).symm

theorem BranchCharts.of_lifts {S P : ℂ → ℂ}
    (f : ∀ a : ℂ, P a = 0 → LiftedParameter S (fun t => a+t^2))
    (g : LiftedParameter S (fun t => (t^2)⁻¹)) :
    BranchCharts S P :=
  BranchCharts.of_parameters (fun a ha => (f a ha).parameter) g.parameter

#print axioms BranchCharts.of_lifts
#print axioms Fractional.invariant
#print axioms LiftedParameter.parameter
end
end Bolza.Projective
