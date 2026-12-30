import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # An entire function with a prescribed leading asymptotic -/
namespace Bolza.Projective
open Polynomial Filter Bornology
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem far : ∀ᶠ z in cobounded ℂ, z ≠ 0 := by
  filter_upwards [(tendsto_inv₀_cobounded' (α := ℂ)).eventually
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))] with z hz
  exact fun e => hz (by simp [e])

theorem entire (n : ℕ) {f : ℂ → ℂ} {a : ℂ} (hf : Differentiable ℂ f)
    (g : Tendsto (fun z => f z * z⁻¹^n) (cobounded ℂ) (𝓝 a)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ P.coeff n = a ∧ ∀ z, P.eval z = f z := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,mul_one] at g
    rw [Metric.cobounded_eq_cocompact] at g
    exact ⟨C a, by simp, by simp, fun z => by simp [hf.apply_eq_of_tendsto_cocompact z g]⟩
  | succ n ih =>
    have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have h₀ : Tendsto (fun z : ℂ => f 0 * z⁻¹^(n+1)) (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f 0)).mul
        ((tendsto_inv₀_cobounded (α := ℂ)).pow (n+1))
    have d : Tendsto (fun z => dslope f 0 z * z⁻¹^n) (cobounded ℂ) (𝓝 a) := by
      have q := g.sub h₀
      rw [sub_zero] at q
      refine q.congr' ?_
      filter_upwards [far] with z hz
      simp only [dslope_of_ne _ hz,slope_def_field,sub_zero,div_eq_mul_inv]
      ring
    obtain ⟨p,hp,co,ev⟩ := ih hd d
    refine ⟨C (f 0)+X*p,?_,?_,?_⟩
    · apply natDegree_add_le_of_degree_le
      · simp
      · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · simp [coeff_X_mul,co]
    · intro z
      rw [eval_add,eval_C,eval_mul,eval_X,ev]
      by_cases hz : z = 0
      · simp [hz]
      rw [dslope_of_ne _ hz,slope_def_field,sub_zero,mul_div_cancel₀ _ hz]
      ring

#print axioms entire
end
end Bolza.Projective
