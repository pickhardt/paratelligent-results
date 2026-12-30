import RealPeriods

/-! Each vector of the period plane is the period of one differential.

On an unbranched sheet the affine extension property in the x coordinate
gives analyticity of the numerator. This makes the period integrands
continuous on the chosen loops. The image of the first-kind forms is
therefore already a complex subspace. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

namespace Quintic.FirstKind
variable {q : Quintic} {f g : ℂ → ℂ}

theorem analytic_off (hf : q.FirstKind f) {x y : ℂ} (h : y^2 = q.f x) (hy : y ≠ 0) :
    AnalyticAt ℂ f x := by
  let w (z : ℂ) := y * (q.f z / q.f x) ^ (1/2:ℂ)
  have ne : q.f x ≠ 0 := h ▸ pow_ne_zero 2 hy
  have eq (z : ℂ) : w z ^ 2 = q.f z := by
    unfold w
    rw [mul_pow,h,← Complex.cpow_nat_mul,
      show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one,mul_div_cancel₀ _ ne]
  have an : AnalyticAt ℂ q.f x := by
    obtain ⟨a,b,c,d,e,E⟩ := q.monic
    rw [funext E]
    fun_prop
  have ws : AnalyticAt ℂ w x := by
    have a : DifferentiableOn ℂ (fun z : ℂ => z^(1/2:ℂ)) Complex.slitPlane :=
      fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt
    have s : q.f x/q.f x ∈ Complex.slitPlane := by
      rw [div_self ne]
      exact Complex.one_mem_slitPlane
    exact analyticAt_const.mul ((a.analyticAt (Complex.isOpen_slitPlane.mem_nhds s)).comp
      (f := fun z => q.f z / q.f x) (x := x) (an.fun_div analyticAt_const ne))
  obtain ⟨G,hG,hg⟩ := hf.affine id w x analyticAt_id ws (Eventually.of_forall eq)
  have wn : w x ≠ 0 := by simp [w,div_self ne,hy]
  apply (hG.fun_mul ws).congr
  filter_upwards [hg,ws.continuousAt.eventually_ne wn] with z hz hn
  simp only [hz hn,deriv_id,id_eq,mul_one,div_mul_cancel₀ _ hn]

theorem zero (q : Quintic) : q.FirstKind 0 where
  affine _ _ _ _ _ _ := ⟨fun _ => 0,analyticAt_const,by simp⟩
  infinity _ _ _ _ _ _ _ := ⟨fun _ => 0,analyticAt_const,by simp⟩

theorem add (hf : q.FirstKind f) (hg : q.FirstKind g) : q.FirstKind (f+g) where
  affine x y t hx hy e := by
    obtain ⟨F,hF,u⟩ := hf.affine x y t hx hy e
    obtain ⟨G,hG,v⟩ := hg.affine x y t hx hy e
    refine ⟨fun s => F s + G s,hF.fun_add hG,?_⟩
    filter_upwards [u,v] with s a b
    intro ne
    rw [a ne,b ne,Pi.add_apply,add_mul,add_div]
  infinity x y t hx hy e ax := by
    obtain ⟨F,hF,u⟩ := hf.infinity x y t hx hy e ax
    obtain ⟨G,hG,v⟩ := hg.infinity x y t hx hy e ax
    refine ⟨fun s => F s + G s,hF.fun_add hG,?_⟩
    filter_upwards [u,v] with s a b
    intro ne nx
    rw [a ne nx,b ne nx,Pi.add_apply,add_mul,add_div]

theorem smul (hf : q.FirstKind f) (r : ℂ) : q.FirstKind (r • f) where
  affine x y t hx hy e := by
    obtain ⟨F,hF,u⟩ := hf.affine x y t hx hy e
    refine ⟨fun s => r*F s,analyticAt_const.fun_mul hF,?_⟩
    filter_upwards [u] with s a
    intro ne
    rw [a ne,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,← mul_assoc]
  infinity x y t hx hy e ax := by
    obtain ⟨F,hF,u⟩ := hf.infinity x y t hx hy e ax
    refine ⟨fun s => r*F s,analyticAt_const.fun_mul hF,?_⟩
    filter_upwards [u] with s a
    intro ne nx
    rw [a ne nx,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,← mul_assoc]

theorem integrable (hf : q.FirstKind f) {x y : ℝ → ℂ} (γ : RegularLoop q.f x y) :
    IntegrableOn (fun t => deriv x t * f (x t) / y t) (Ioc (0:ℝ) 1) volume := by
  have c : ContinuousOn (fun t => f (x t)) (Icc (0:ℝ) 1) := by
    intro t ht
    exact ((hf.analytic_off (γ.onCurve _ ht) (γ.nonzero _ ht)).continuousAt.comp
      (f := x) (x := t) (γ.diff _ ht).continuousAt).continuousWithinAt
  exact ((γ.smooth.mul c).div γ.lift γ.nonzero).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end Quintic.FirstKind

namespace Paths
variable {q : Quintic} (b : Paths q)

theorem period_add {f g : ℂ → ℂ} (hf : q.FirstKind f) (hg : q.FirstKind g) :
    b.period (f+g) = b.period f + b.period g := by
  funext i
  simp only [period,Pi.add_apply,mul_add,add_div]
  exact integral_add (hf.integrable (b.regular i)) (hg.integrable (b.regular i))

theorem period_smul (r : ℂ) (f : ℂ → ℂ) : b.period (r • f) = r • b.period f := by
  funext i
  simp only [period,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  ring

theorem generators (z : Ambient) (hz : z ∈ b.plane) :
    ∃ f, q.FirstKind f ∧ b.period f = z := by
  unfold plane at hz
  induction hz using Submodule.span_induction with
  | mem v hv => exact hv
  | zero => exact ⟨0,Quintic.FirstKind.zero q,by funext i; simp [period]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hy
    exact ⟨f+g,hf.add hg,b.period_add hf hg⟩
  | smul r x _ e =>
    obtain ⟨f,hf,rfl⟩ := e
    exact ⟨r • f,hf.smul r,b.period_smul r f⟩

#print axioms generators
end Paths
end
end Bolza.Geo
