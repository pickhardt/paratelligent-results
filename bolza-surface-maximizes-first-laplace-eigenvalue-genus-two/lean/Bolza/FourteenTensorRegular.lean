import FourteenTensorChart
import FourteenBracket
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-! The basis change need only hold away from ramification and
infinity. The identity principle gives the homogeneous equations
everywhere, using the normalized bracket recurrence on that open set. -/
namespace Bolza.ChartTensor
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def ordinary (p : Quintic) (C : Change) (z : Pair ℂ) : Prop :=
  monic C z false ≠ 0 ∧ p.eval (monic C z true / monic C z false) ≠ 0

private theorem coordinate (z : Pair ℂ) (i : Bool) :
    AnalyticAt ℂ (fun u : Pair ℂ => u i) z :=
  (ContinuousLinearMap.proj i : Pair ℂ →L[ℂ] ℂ).analyticAt z

private theorem analytic_monic (C : Change) (z : Pair ℂ) (i : Bool) :
    AnalyticAt ℂ (fun u => monic C u i) z :=
  ((coordinate z false).fun_mul analyticAt_const).fun_add
    ((coordinate z true).fun_mul analyticAt_const)

variable {p : Quintic} {C : Change} {z₀ : Pair ℂ}

theorem ordinary.near (a : ordinary p C z₀) : ∀ᶠ z in 𝓝 z₀, ordinary p C z := by
  have u := (analytic_monic C z₀ false).continuousAt
  have w := (analytic_monic C z₀ true).continuousAt
  have c : Continuous p.eval := by unfold Quintic.eval; fun_prop
  exact (u.eventually_ne a.1).and ((c.continuousAt.comp (w.div u a.1)).eventually_ne a.2)

theorem ordinary.third (a : ordinary p C z₀) (R : Bin₂)
    (e : ∀ z, ordinary p C z → R.poly (z false) (z true) =
      monic C z false ^ 2 * Bracket.N p 3 (monic C z true / monic C z false)) :
    ∀ z : Pair ℂ, R.poly (z false) (z true) =
      (-40) * (p.σ*(monic C z true)^2 + p.τ*monic C z false*monic C z true +
        p.υ*(monic C z false)^2) := by
  apply congrFun
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z₀)
  · intro z _
    have u := coordinate z false
    have w := coordinate z true
    exact ((analyticAt_const.fun_mul (u.pow 2)).fun_add
      ((analyticAt_const.fun_mul u).fun_mul w)).fun_add (analyticAt_const.fun_mul (w.pow 2))
  · intro z _
    have u := analytic_monic C z false
    have w := analytic_monic C z true
    exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul (w.pow 2)).fun_add
      ((analyticAt_const.fun_mul u).fun_mul w)).fun_add (analyticAt_const.fun_mul (u.pow 2)))
  filter_upwards [a.near] with z hz
  rw [e z hz,Bracket.third_regular p hz.2]
  have hu := hz.1
  field_simp
  ring

theorem ordinary.fifth (a : ordinary p C z₀) (R : Bin₄)
    (e : ∀ z, ordinary p C z → R.poly (z false) (z true) =
      monic C z false ^ 4 * Bracket.N p 5 (monic C z true / monic C z false)) :
    ∀ z : Pair ℂ, R.poly (z false) (z true) =
      p.n4*(monic C z true)^4 + p.n3*monic C z false*(monic C z true)^3 +
      p.n2*(monic C z false)^2*(monic C z true)^2 + p.n1*(monic C z false)^3*monic C z true +
      p.n0*(monic C z false)^4 := by
  apply congrFun
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z₀)
  · intro z _
    have u := coordinate z false
    have w := coordinate z true
    exact ((((analyticAt_const.fun_mul (u.pow 4)).fun_add
      ((analyticAt_const.fun_mul (u.pow 3)).fun_mul w)).fun_add
      ((analyticAt_const.fun_mul (u.pow 2)).fun_mul (w.pow 2))).fun_add
      ((analyticAt_const.fun_mul u).fun_mul (w.pow 3))).fun_add (analyticAt_const.fun_mul (w.pow 4))
  · intro z _
    have u := analytic_monic C z false
    have w := analytic_monic C z true
    exact ((((analyticAt_const.fun_mul (w.pow 4)).fun_add
      ((analyticAt_const.fun_mul u).fun_mul (w.pow 3))).fun_add
      ((analyticAt_const.fun_mul (u.pow 2)).fun_mul (w.pow 2))).fun_add
      ((analyticAt_const.fun_mul (u.pow 3)).fun_mul w)).fun_add (analyticAt_const.fun_mul (u.pow 4))
  filter_upwards [a.near] with z hz
  rw [e z hz,Bracket.fifth_regular p hz.2]
  have k := (div_mul_cancel₀ (monic C z true) hz.1).symm
  conv_rhs => rw [k]
  ring

#print axioms ordinary.third
#print axioms ordinary.fifth
end
end Bolza.ChartTensor

/-! A single invertible basis change and two regular-locus polynomial
identities suffice, with explicit Bombieri norms in the orthonormal
basis. No hypotheses are imposed on the six missing directions. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

theorem nonbranch (p : Quintic) : ∃ x, p.eval x ≠ 0 := by
  by_contra! h
  unfold Quintic.eval at h
  have eq : (1:ℂ) = 0 := by
    linear_combination (h 3 - 5*h 2 + 10*h 1 - 10*h 0 + 5*h (-1) - h (-2)) / 120
  exact one_ne_zero eq

theorem ordinary.exists_of_onto (p : Quintic) {C : Change}
    (onto : Function.Surjective (monic C)) : ∃ z, ordinary p C z := by
  obtain ⟨x,hx⟩ := nonbranch p
  obtain ⟨z,e⟩ := onto (vec 1 x)
  exact ⟨z,by simp [ordinary,e,vec,hx]⟩

def BracketForms.of_regular {p : Quintic} {r v : ℝ} (C : Change)
    (onto : Function.Surjective (monic C)) (R₃ : Bin₂) (R₅ : Bin₄)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (h₃ : R₃.sq = r^2) (h₅ : R₅.sq = v^2)
    (t : ∀ z, ordinary p C z → R₃.poly (z false) (z true) =
      monic C z false ^ 2 * Bracket.N p 3 (monic C z true / monic C z false))
    (f : ∀ z, ordinary p C z → R₅.poly (z false) (z true) =
      monic C z false ^ 4 * Bracket.N p 5 (monic C z true / monic C z false)) :
    BracketForms p r v :=
  let a := (ordinary.exists_of_onto p onto).choose_spec
  ⟨C,R₃,R₅,hr,hv,h₃,h₅,a.third R₃ t,a.fifth R₅ f⟩

#print axioms nonbranch
#print axioms BracketForms.of_regular
end
end Bolza.ChartTensor
