import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # The trace bound for almost-everywhere evaluation

The null set in a bound on an L² function can depend on that function.
For a fixed finite orthonormal family we impose all inequalities for
a countable dense set of coefficients at once. Continuity in those
coefficients then allows us to use the conjugate values at each point.
-/
namespace Bolza.WeakRank
open MeasureTheory TopologicalSpace
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ι : Type} [Fintype ι] {v : ι → Lp ℂ 2 μ}

private theorem power (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i, c i • v i‖^2 = ∑ i, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  have t := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at t
  simp only [Complex.conj_mul'] at t
  rw [Complex.ofReal_sum,Complex.ofReal_pow]
  simp_rw [Complex.ofReal_pow]
  exact t

omit [Fintype ι] in
private theorem expand (v : ι → Lp ℂ 2 μ) (c : ι → ℂ) (s : Finset ι) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, c i * v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | @insert i s ne ih =>
    simp only [Finset.sum_insert ne]
    filter_upwards [Lp.coeFn_add (c i • v i) (∑ j ∈ s, c j • v j),
      Lp.coeFn_smul (c i) (v i),ih] with x h k e
    rw [h,Pi.add_apply,k,Pi.smul_apply,smul_eq_mul,e]

variable {C : ℝ} (hv : Orthonormal ℂ v)
    (point : ∀ c : ι → ℂ, ∀ᵐ x ∂μ,
      ‖(∑ i, c i • v i : Lp ℂ 2 μ) x‖^2 ≤ C * ‖∑ i, c i • v i‖^2)

include hv point in
theorem simultaneous :
    ∀ᵐ x ∂μ, ∀ c : ι → ℂ, ‖∑ i, c i * v i x‖^2 ≤ C * ∑ i, ‖c i‖^2 := by
  let d := denseSeq (ι → ℂ)
  have base : ∀ᵐ x ∂μ, ∀ n : ℕ,
      ‖∑ i, d n i * v i x‖^2 ≤ C * ∑ i, ‖d n i‖^2 := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [point (d n),expand v (d n) Finset.univ] with x h e
    rwa [e,power hv] at h
  filter_upwards [base] with x h c
  apply le_on_closure (s:=Set.range d)
    (f:=fun a : ι → ℂ => ‖∑ i, a i * v i x‖^2)
    (g:=fun a : ι → ℂ => C * ∑ i, ‖a i‖^2)
  · rintro _ ⟨n,rfl⟩
    exact h n
  · exact ((continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul continuous_const).norm.pow 2).continuousOn
  · exact (continuous_const.mul (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).norm.pow 2)).continuousOn
  · exact denseRange_denseSeq _ c

include hv point in
theorem density_bound [Nonempty ι] : ∀ᵐ x ∂μ, (∑ i, ‖v i x‖^2) ≤ C := by
  filter_upwards [simultaneous hv point] with x h
  have pos : 0 ≤ C := by
    have k := (sq_nonneg _).trans (h (fun _ => 1))
    simp only [norm_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at k
    exact nonneg_of_mul_nonneg_left k (by exact_mod_cast Fintype.card_pos (α:=ι))
  let t := ∑ i, ‖v i x‖^2
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i, conj (v i x) * v i x = (t : ℂ) := by
    simp only [t,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  have k := h (fun i => conj (v i x))
  simp only [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,Complex.norm_conj] at k
  change t ≤ C
  rcases ht.eq_or_lt with z|p
  · exact z.symm.le.trans pos
  · rw [sq] at k
    exact le_of_mul_le_mul_right k p

include hv point in
theorem trace_bound [Nonempty ι] [IsFiniteMeasure μ] :
    (Fintype.card ι : ℝ) ≤ μ.real Set.univ * C := by
  have hi (i : ι) : Integrable (fun x => ‖v i x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hi' : Integrable (fun x => ∑ i, ‖v i x‖^2) μ :=
    integrable_finset_sum _ fun i _ => hi i
  have qi (i : ι) : (∫ x, ‖v i x‖^2 ∂μ) = 1 := by
    have e := real_inner_self_eq_norm_sq (v i)
    rw [L2.inner_def,hv.norm_eq_one i,one_pow] at e
    simp_rw [real_inner_self_eq_norm_sq] at e
    exact e
  have h := integral_mono_ae hi' (integrable_const C) (density_bound hv point)
  rw [integral_finset_sum _ (f:=fun i x => ‖v i x‖^2) (fun i _ => hi i),integral_const] at h
  simpa only [qi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul] using h

include hv point in
theorem too_many [Nonempty ι] [IsFiniteMeasure μ] (small : μ.real Set.univ * C < Fintype.card ι) :
    False :=
  not_lt_of_ge (trace_bound hv point) small

#print axioms simultaneous
#print axioms density_bound
#print axioms trace_bound
end
end Bolza.WeakRank
