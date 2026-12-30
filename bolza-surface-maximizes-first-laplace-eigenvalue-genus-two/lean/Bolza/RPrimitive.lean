import RPrLinear

/-! # Two holomorphic tests for the primitive law on every quintic

Construct primitives of arbitrary first-kind forms by linear combination.
The local potential data and the arc integral formula are only required
for the two differentials dx/y and x dx/y.
-/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodHodge
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000

def MonicPrimitives (h : IntegralHomology) (paths : ∀ q : Quintic, Paths q) : Prop :=
  ∀ (q : Quintic) (j : Fin 2), ∃ A : Potentials q (fun z => z^j.val),
    ∀ (γ : ℝ → q.Curve), Arc γ → γ 1 = γ 0 →
      (∫ t in Set.Ioc (0:ℝ) 1, deriv (A.F (γ t) ∘ γ) t) =
        ∑ i, (h.read q (fun t => γ t) i : ℂ) * (paths q).period (fun z => z^j.val) i

variable {h : IntegralHomology} {paths : ∀ q : Quintic, Paths q}

theorem monic_first (q : Quintic) (j : Fin 2) : q.FirstKind (fun z => z^j.val) := by
  have e : (fun z : ℂ => z^j.val) = (fun z : ℂ => if j = 0 then 1 else z) := by
    funext z
    fin_cases j <;> simp
  rw [e]
  exact q.elementary j

theorem Primitives.monic (p : Primitives h paths) : MonicPrimitives h paths :=
  fun q j => p q _ (monic_first q j)

private theorem period_linear {q : Quintic} (p : Paths q) (c d : ℂ) :
    p.period (fun z => c+d*z) =
      c • p.period (fun z => z^(0:Fin 2).val) + d • p.period (fun z => z^(1:Fin 2).val) := by
  let a := fun z : ℂ => z^(0:Fin 2).val
  let b := fun z : ℂ => z^(1:Fin 2).val
  have e : (fun z : ℂ => c+d*z) = c • a + d • b := by funext z; simp [a,b]
  rw [e,p.period_add ((monic_first q 0).smul c) ((monic_first q 1).smul d),p.period_smul,p.period_smul]

theorem MonicPrimitives.full (p : MonicPrimitives h paths)
    (span : ∀ (q : Quintic) (f : ℂ → ℂ), q.FirstKind f →
      ∃ c d : ℂ, (∀ z : ℂ, q.f z ≠ 0 → f z = c + d*z) ∧
        (paths q).period f = (paths q).period (fun x => c+d*x)) :
    Primitives h paths := by
  intro q f hf
  obtain ⟨A,ha⟩ := p q 0
  obtain ⟨B,hb⟩ := p q 1
  obtain ⟨c,d,e,ez⟩ := span q f hf
  have linear (z : ℂ) (hz : q.f z ≠ 0) :
      f z = c * z^(0:Fin 2).val + d * z^(1:Fin 2).val := by simpa using e z hz
  refine ⟨A.combine B c d linear,?_⟩
  intro γ a w
  refine (A.integral_combine B c d linear a).trans ?_
  unfold Potentials.onArc
  rw [ha γ a w,hb γ a w,ez,period_linear,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms Primitives.monic
#print axioms MonicPrimitives.full
end
end Bolza.Geo.Natural
