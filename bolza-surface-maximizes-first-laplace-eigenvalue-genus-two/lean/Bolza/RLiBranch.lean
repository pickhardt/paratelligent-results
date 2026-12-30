import IPeriodPair
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Removing the numerator singularity at a simple branch

At a simple root a the coordinate x = a + t² gives an analytic
ordinate t B(x), with B(a) nonzero. Thus the pulled-back coefficient
determines the limiting value of the numerator. The same argument
will apply to the reciprocal polynomial at zero.
-/
namespace Bolza.Geo.Quintic
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

theorem simple_isolated {Q : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ Q a)
    (z : Q a = 0) (n : deriv Q a ≠ 0) : ∀ᶠ x in 𝓝[≠] a, Q x ≠ 0 := by
  have cont : ContinuousAt (dslope Q a) a := continuousAt_dslope_same.mpr h.differentiableAt
  have nz : dslope Q a a ≠ 0 := by rwa [dslope_same]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (cont.eventually_ne nz),self_mem_nhdsWithin]
    with x h₁ h₂
  have e := sub_smul_dslope Q a x
  rw [smul_eq_mul,z,sub_zero] at e
  rw [← e]
  exact mul_ne_zero (sub_ne_zero.mpr h₂) h₁

private theorem factor_sq {Q : ℂ → ℂ} (A : ∀ x, AnalyticAt ℂ Q x) {a : ℂ}
    (z : Q a = 0) (n : deriv Q a ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B a ∧ B a ≠ 0 ∧ ∀ x, (x - a) * B x ^ 2 = Q x := by
  let L := dslope Q a
  have D : DifferentiableOn ℂ L Set.univ :=
    (Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 a)).mpr
      (fun x _ => (A x).differentiableAt.differentiableWithinAt)
  have an : AnalyticAt ℂ L a := D.analyticAt Filter.univ_mem
  have hn : L a ≠ 0 := by unfold L; rwa [dslope_same]
  let B (x : ℂ) := SheetPair.root L a * (L x / L a) ^ (1/2:ℂ)
  have eq (x : ℂ) : B x ^ 2 = L x := by
    unfold B
    rw [mul_pow,SheetPair.root_sq,← Complex.cpow_nat_mul,
      show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one,mul_div_cancel₀ _ hn]
  refine ⟨B,?_,fun e => hn (by rw [← eq a,e]; simp),?_⟩
  · have d : DifferentiableOn ℂ (fun x : ℂ => x^(1/2:ℂ)) Complex.slitPlane :=
      fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt
    have s : L a / L a ∈ Complex.slitPlane := by
      rw [div_self hn]
      exact Complex.one_mem_slitPlane
    exact analyticAt_const.mul ((d.analyticAt (Complex.isOpen_slitPlane.mem_nhds s)).comp
      (f := fun x => L x / L a) (x := a) (an.fun_div analyticAt_const hn))
  · intro x
    rw [eq]
    simpa only [smul_eq_mul,z,sub_zero] using sub_smul_dslope Q a x

theorem branch_limit {Q f : ℂ → ℂ} (A : ∀ x, AnalyticAt ℂ Q x) {a : ℂ}
    (z : Q a = 0) (n : deriv Q a ≠ 0)
    (h : ∀ u v : ℂ → ℂ, AnalyticAt ℂ u 0 → AnalyticAt ℂ v 0 → u 0 = a →
      (∀ s, v s ^ 2 = Q (u s)) → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
        ∀ᶠ s in 𝓝 0, v s ≠ 0 → u s ≠ a → g s = f (u s) * deriv u s / v s) :
    ∃ c : ℂ, Tendsto f (𝓝[≠] a) (𝓝 c) := by
  obtain ⟨B,b,bn,eq⟩ := factor_sq A z n
  let u (s : ℂ) := a + s^2
  let v (s : ℂ) := s * B (u s)
  have zero : u 0 = a := by simp [u]
  have au : AnalyticAt ℂ u 0 := analyticAt_const.fun_add (analyticAt_id.pow 2)
  have av : AnalyticAt ℂ v 0 := analyticAt_id.fun_mul
    ((show AnalyticAt ℂ B (u 0) by rwa [zero]).comp au)
  have e (s : ℂ) : v s ^ 2 = Q (u s) := by
    rw [← eq (u s)]
    simp [u,v,mul_pow]
  obtain ⟨g,ag,he⟩ := h u v au av zero e
  let T (x : ℂ) := (x - a) ^ (1/2:ℂ)
  have T2 (x : ℂ) : T x ^ 2 = x - a := SheetPair.root_sq (fun x => x - a) x
  have uT (x : ℂ) : u (T x) = x := by unfold u; rw [T2]; ring
  have lim : Tendsto T (𝓝[≠] a) (𝓝 0) := by
    have p : ContinuousAt (fun x : ℂ => x ^ (1/2:ℂ)) (a-a) :=
      Complex.continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)
    have c : ContinuousAt T a := p.comp (f := fun x => x-a) (continuousAt_id.sub continuousAt_const)
    have t : T a = 0 := pow_eq_zero (n:=2) (by rw [T2,sub_self])
    rw [← t]
    exact c.continuousWithinAt
  refine ⟨g 0 * B a / 2,?_⟩
  apply (((ag.continuousAt.tendsto.comp lim).mul b.continuousAt.continuousWithinAt).div_const
    (2:ℂ)).congr'
  filter_upwards [lim.eventually he,mem_nhdsWithin_of_mem_nhds (b.continuousAt.eventually_ne bn),
    self_mem_nhdsWithin] with x hx bx nx
  have xn : x ≠ a := nx
  have tn : T x ≠ 0 := by
    intro e
    exact sub_ne_zero.mpr xn (by rw [← T2,e]; simp)
  have vn : v (T x) ≠ 0 := by unfold v; rw [uT]; exact mul_ne_zero tn bx
  have d : deriv u (T x) = 2 * T x := by
    simp [u]
  change g (T x) * B x / 2 = f x
  rw [hx vn (by rwa [uT]),d]
  unfold v
  rw [uT]
  field_simp
  ring

#print axioms branch_limit
end
end Bolza.Geo.Quintic
