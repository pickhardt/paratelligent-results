import PeriodRisePrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Periods on closed lifts of C¹ paths in the regular locus.
The local functions describing a lift may vary with the parameter.
The formula for the primitive is global, so its endpoint values agree. -/
namespace Bolza.PC
open MeasureTheory Filter Topology
noncomputable section

structure Cycle where
  x : ℝ → ℂ
  y : ℝ → ℂ
  diff : ∀ t ∈ Set.Icc (0:ℝ) 1, DifferentiableAt ℝ x t
  smooth : ContinuousOn (deriv x) (Set.Icc (0:ℝ) 1)
  lift : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ f : ℂ → ℂ, Branch f (x t) ∧ y =ᶠ[𝓝 t] f ∘ x
  closedX : x 1 = x 0
  closedY : y 1 = y 0

namespace Cycle
variable (γ : Cycle)

def form (k : ℤ) (n : ℕ) (t : ℝ) : ℂ := deriv γ.x t * alpha k n (γ.x t) (γ.y t)
def period (k : ℤ) (n : ℕ) : ℂ := ∫ t in Set.Ioc (0:ℝ) 1, γ.form k n t

theorem x_cont : ContinuousOn γ.x (Set.Icc (0:ℝ) 1) :=
  fun t ht => (γ.diff t ht).continuousAt.continuousWithinAt

theorem y_cont : ContinuousOn γ.y (Set.Icc (0:ℝ) 1) := by
  intro t ht
  obtain ⟨f,b,e⟩ := γ.lift t ht
  exact ((b.diff.continuousAt.comp (γ.diff t ht).continuousAt).congr e.symm).continuousWithinAt

theorem x_ne (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : γ.x t ≠ 0 := by
  obtain ⟨_,b,_⟩ := γ.lift t ht
  exact b.nonzero

theorem y_ne (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : γ.y t ≠ 0 := by
  obtain ⟨f,b,e⟩ := γ.lift t ht
  rw [e.eq_of_nhds]
  exact b.regular

theorem equation (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : γ.y t ^ 2 = γ.x t ^ 5 - γ.x t := by
  obtain ⟨f,b,e⟩ := γ.lift t ht
  rw [e.eq_of_nhds]
  exact b.equation

theorem form_cont (k : ℤ) (n : ℕ) : ContinuousOn (γ.form k n) (Set.Icc (0:ℝ) 1) :=
  γ.smooth.mul ((γ.x_cont.zpow₀ k (fun t ht => Or.inl (γ.x_ne t ht))).mul
    (γ.y_cont.zpow₀ (-(2*(n:ℤ)+1)) (fun t ht => Or.inl (γ.y_ne t ht))))

theorem form_int (k : ℤ) (n : ℕ) :
    IntervalIntegrable (γ.form k n) volume (0:ℝ) 1 :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le zero_le_one]
    exact γ.form_cont k n)

theorem exactness {a b : ℂ} {k l : ℤ} {n r : ℕ} (e : ExactPair a k n b l r) :
    a * γ.period k n = b * γ.period l r := by
  obtain ⟨c,i,j,hd⟩ := e
  let F (t : ℝ) := c * (γ.x t ^ i * γ.y t ^ j)
  let G (t : ℝ) := a * γ.form k n t - b * γ.form l r t
  have eq (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt F (G t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨f,h,ef⟩ := γ.lift t ht
    have d := (hd f (γ.x t) h).scomp t (γ.diff t ht).hasDerivAt
    have cF : F =ᶠ[𝓝 t] (fun z => c * (z ^ i * f z ^ j)) ∘ γ.x := by
      filter_upwards [ef] with s hs
      simp only [F, hs, Function.comp_apply]
    have cG : G t = deriv γ.x t •
        (a * alpha k n (γ.x t) (f (γ.x t)) - b * alpha l r (γ.x t) (f (γ.x t))) := by
      simp only [G,form,ef.eq_of_nhds,Function.comp_apply,smul_eq_mul]
      ring
    rw [cG]
    exact d.congr_of_eventuallyEq cF
  have ka := (γ.form_int k n).const_mul a
  have lb := (γ.form_int l r).const_mul b
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt eq (ka.sub lb)
  have hc : F 1 = F 0 := by simp only [F,γ.closedX,γ.closedY]
  unfold G at v
  rw [hc,sub_self, intervalIntegral.integral_sub ka lb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at v
  exact sub_eq_zero.mp v

#print axioms exactness
end Cycle
end
end Bolza.PC
