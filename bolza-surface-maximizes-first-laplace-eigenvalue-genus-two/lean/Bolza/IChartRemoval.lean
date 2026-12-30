import IChartQuintic
import RealCurveCharts

/-! # Extension across the exceptional fibers

On either algebraic patch, a continuous local parametrization gives a
continuous pair (u,v). Injectivity separates the zero of v at a branch
point. Holomorphicity of u on the remaining points gives first the
extension of u, then that of v by local inversion of the square.
-/
namespace Bolza.Crossing.Parameter
open Filter Topology Set Metric Geo.Quintic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem ordinate {v f : ℂ → ℂ} {w : ℂ} (a : AnalyticAt ℂ f w)
    (c : ContinuousAt v w) (n : v w ≠ 0) (m : ∀ᶠ z in 𝓝 w, v z ^ 2 = f z) :
    DifferentiableAt ℂ v w := by
  let F := fun z : ℂ => z^2
  have A : AnalyticAt ℂ F (v w) := analyticAt_id.pow 2
  have d : deriv F (v w) ≠ 0 := by
    unfold F
    rw [(hasDerivAt_pow 2 (v w)).deriv]
    simpa using (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) n)
  have b : HasStrictDerivAt F (deriv F (v w)) (v w) := A.hasStrictFDerivAt.hasStrictDerivAt
  have e := b.hasStrictFDerivAt_equiv d
  let g := (e.toPartialHomeomorph F).symm
  have ag : AnalyticAt ℂ g (F (v w)) :=
    (e.toPartialHomeomorph F).analyticAt_symm' e.mem_toPartialHomeomorph_source
      A e.hasFDerivAt.fderiv
  have y : F (v w) = f w := m.self_of_nhds
  rw [y] at ag
  have V : ∀ᶠ z in 𝓝 w, g (F (v z)) = v z := c.eventually e.eventually_left_inverse
  apply (ag.comp a).differentiableAt.congr_of_eventuallyEq
  filter_upwards [V,m] with z h i
  rw [Function.comp_apply,← i]
  exact h.symm

private theorem isolated {P : ℂ → ℂ} {J : ℂ → locusOf P}
    (c : ContinuousAt J 0) (one : ∀ᶠ z in 𝓝 (0:ℂ), J z = J 0 → z = 0)
    (a : AnalyticAt ℂ P (J 0).val.1)
    (simple : P (J 0).val.1 = 0 → deriv P (J 0).val.1 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (J z).val.2 ≠ 0 := by
  have C := continuous_subtype_val.continuousAt.comp c
  by_cases q : (J 0).val.2 = 0
  · have e : P (J 0).val.1 = 0 := by
      have h : (J 0).val.2 ^ 2 = P (J 0).val.1 := (J 0).property
      rw [← h,q]; norm_num
    have st : HasStrictDerivAt P (deriv P (J 0).val.1) (J 0).val.1 :=
      a.hasStrictFDerivAt.hasStrictDerivAt
    have iso := st.hasStrictFDerivAt_equiv (simple e)
    let g := iso.toPartialHomeomorph P
    have B : g.source ∈ 𝓝 (J 0).val.1 := g.open_source.mem_nhds iso.mem_toPartialHomeomorph_source
    have I : InjOn P g.source := g.injOn
    rw [eventually_nhdsWithin_iff]
    filter_upwards [one,C.fst B] with z s bz
    intro n t
    apply n
    apply s
    apply Subtype.ext
    refine Prod.ext (I bz (mem_of_mem_nhds B) ?_) (t.trans q.symm)
    have h : (J z).val.2 ^ 2 = P (J z).val.1 := (J z).property
    change P (J z).val.1 = _
    rw [← h,t,e]; norm_num
  · exact (C.snd.eventually_ne q).filter_mono nhdsWithin_le_nhds

theorem extend {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    (c : Tube.Centered p) (x : X) {P : ℂ → ℂ} {L : ℂ × ℂ → X}
    {A : locusOf P → X} (op : IsOpenEmbedding A) (read : ∀ y, A y = L y.val)
    (y : locusOf P) (mid : A y = x)
    (poly : ∀ z, AnalyticAt ℂ P z)
    (simple : P y.val.1 = 0 → deriv P y.val.1 ≠ 0)
    (proj : ∀ J : ℂ → locusOf P, ∀ t ∈ ball (0:ℂ) 1,
      (∀ᶠ s in 𝓝 t, p x s = A (J s)) → (J t).val.2 ≠ 0 →
      DifferentiableAt ℂ (fun s => (J s).val.1) t) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = y.val.1 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = P (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), p x r = L (u r,v r) := by
  letI : Nonempty (locusOf P) := ⟨y⟩
  let E := op.toPartialHomeomorph A
  let J := E.symm ∘ p x
  obtain ⟨B,o,b⟩ := c.op x
  have I : InjOn (p x) B.source := b ▸ B.injOn
  have C : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (p x) z := by
    filter_upwards [B.open_source.mem_nhds o] with z h
    rw [← b]
    exact B.continuousAt h
  have m : p x 0 ∈ E.target := by
    rw [c.center,← mid]
    exact E.map_source (show y ∈ E.source from mem_univ y)
  have M : ∀ᶠ z in 𝓝 (0:ℂ), p x z ∈ E.target :=
    C.self_of_nhds (E.open_target.mem_nhds m)
  have K : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt J z := by
    filter_upwards [C,M] with z r h
    exact (E.symm.continuousAt h).comp r
  have H : ∀ᶠ z in 𝓝 (0:ℂ), p x z = A (J z) := by
    filter_upwards [M] with z h
    exact (E.right_inv h).symm
  have j : J 0 = y := op.injective (H.self_of_nhds.symm.trans ((c.center _).trans mid.symm))
  have i : ∀ᶠ z in 𝓝 (0:ℂ), J z = J 0 → z = 0 := by
    filter_upwards [H,B.open_source.mem_nhds o] with z h pz
    intro hz
    exact I pz o (h.trans ((congrArg A hz).trans H.self_of_nhds.symm))
  have n := isolated K.self_of_nhds i (poly _) (by rw [j]; exact simple)
  let u := fun z => (J z).val.1
  let v := fun z => (J z).val.2
  have R : ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (fun t => (J t).val) z := by
    filter_upwards [K] with z k
    exact continuous_subtype_val.continuousAt.comp k
  have a : AnalyticAt ℂ u 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ R.self_of_nhds.fst
    filter_upwards [n,H.eventually_nhds.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos)] with z nz h b
    exact proj J z b h nz
  have d : AnalyticAt ℂ v 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ R.self_of_nhds.snd
    filter_upwards [n,R.filter_mono nhdsWithin_le_nhds,
      a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z nz r az
    exact ordinate ((poly _).comp az) r.snd nz (Eventually.of_forall fun t => (J t).property)
  refine ⟨u,v,a,d,congrArg (fun w => w.val.1) j,Eventually.of_forall fun t => (J t).property,?_⟩
  filter_upwards [H] with t h
  exact h.trans (read (J t))

#print axioms extend
end
end Bolza.Crossing.Parameter
