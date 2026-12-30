import DiskCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Local coordinates on the curve. The first projection is a parameter
off the branch divisor. At ramification, the second projection is a
parameter because the defining polynomial has a simple zero. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem invert_parameter {x : ℂ → ℂ} (a : AnalyticAt ℂ x 0) (d : deriv x 0 ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (x 0) ∧ f (x 0) = 0 ∧
      ∀ᶠ u in 𝓝 (x 0), x (f u) = u := by
  have h : HasStrictDerivAt x (deriv x 0) 0 := a.hasStrictFDerivAt.hasStrictDerivAt
  have e := h.hasStrictFDerivAt_equiv d
  refine ⟨_,?_,e.localInverse_apply_image,e.eventually_right_inverse⟩
  exact (e.toPartialHomeomorph x).analyticAt_symm' e.mem_toPartialHomeomorph_source
    a e.hasFDerivAt.fderiv

def parameter (w : Coord) : Coord → ℂ := if w.2 = 0 then Prod.snd else Prod.fst

theorem parameter_analytic (w : Coord) : AnalyticAt ℂ (parameter w) w := by
  unfold parameter
  split
  · exact analyticAt_snd
  · exact analyticAt_fst

private def factor (x y : ℂ) := x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 - 1

private theorem factor_ne {i : Bool} {p : Point} {w : Coord} (h : Coordinates i p w)
    (hw : w.2 = 0) :
    ∀ᶠ t : Coord × Coord in 𝓝 (w,w), factor t.1.1 t.2.1 ≠ 0 := by
  have e : 5*w.1^4 - 1 ≠ 0 := h.nonsingular.resolve_left (by simp [hw])
  have a : factor w.1 w.1 ≠ 0 := by
    rw [show factor w.1 w.1 = 5*w.1^4 - 1 by unfold factor; ring]
    exact e
  have c : Continuous (fun t : Coord × Coord => factor t.1.1 t.2.1) := by
    unfold factor
    fun_prop
  exact c.continuousAt.eventually_ne a

theorem parameter_unique {i : Bool} {p : Point} {w : Coord} (h : Coordinates i p w) :
    ∀ᶠ t : Coord × Coord in 𝓝 (w,w), ∀ p₁ p₂, Coordinates i p₁ t.1 →
      Coordinates i p₂ t.2 → parameter w t.1 = parameter w t.2 → p₁ = p₂ := by
  by_cases hw : w.2 = 0
  · filter_upwards [factor_ne h hw] with t ht
    intro p₁ p₂ h₁ h₂ e
    rw [parameter,if_pos hw] at e
    have eq := h₁.equation
    rw [e,h₂.equation] at eq
    have u : P t.1.1 = P t.2.1 := by cases i <;> simpa using eq.symm
    have v : (t.1.1-t.2.1) * factor t.1.1 t.2.1 = 0 := by
      rw [show (t.1.1-t.2.1) * factor t.1.1 t.2.1 = P t.1.1 - P t.2.1 by
        unfold factor P; ring, u,sub_self]
    have r : t.1 = t.2 := Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right ht)) e
    exact (r ▸ h₁ : Coordinates i p₁ t.2).unique h₂
  · have a : w.2 + w.2 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hw
    have c : Continuous (fun t : Coord × Coord => t.1.2 + t.2.2) := by fun_prop
    filter_upwards [c.continuousAt.eventually_ne a] with t ht
    intro p₁ p₂ h₁ h₂ e
    rw [parameter,if_neg hw] at e
    have v : (t.1.2+t.2.2) * (t.1.2-t.2.2) = 0 := by
      rw [← sq_sub_sq,h₁.equation,h₂.equation,e,sub_self]
    have r : t.1 = t.2 := Prod.ext e (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left ht))
    exact (r ▸ h₁ : Coordinates i p₁ t.2).unique h₂

#print axioms invert_parameter
#print axioms parameter_unique
end
end Bolza.Geo.DiskCharts
